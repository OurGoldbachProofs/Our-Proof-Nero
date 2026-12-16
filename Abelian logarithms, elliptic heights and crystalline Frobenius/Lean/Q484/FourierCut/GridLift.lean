import Q484.PositiveSection.Period

namespace Q484.FourierCut
open Q484.Readout Q484.Main Matrix
noncomputable section

def gridPoint {d N : ℕ} (x : Fin d → Fin N) (i : Fin d) : ℝ :=
  (x i).val / (N : ℝ)

theorem gridPoint_mem {d N : ℕ} (x : Fin d → Fin N) (i : Fin d) :
    gridPoint x i ∈ Set.Ico (0 : ℝ) 1 := by
  have hi : ((x i).val : ℝ) < N := by exact_mod_cast (x i).isLt
  have hn : (0 : ℝ) < N := lt_of_le_of_lt (Nat.cast_nonneg _) hi
  exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le, (div_lt_one hn).mpr hi⟩

variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
    {k N : ℕ} [NeZero N] (e : (I → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (I → ℂ)) (u : V)

def gridComplexLift (r : Fin k) (j : Option I) :
    (Fin (Fintype.card (Fin k × Letter I)) → ℂ) →L[ℂ] (I → ℂ) :=
  let read : Letter I → (Fin (Fintype.card (Fin k × Letter I)) → ℂ) →L[ℂ] ℂ :=
    fun l => ContinuousLinearMap.proj (Fintype.equivFin (Fin k × Letter I) (r, l))
  let period := (e.trans t).toLinearMap.toContinuousLinearMap
  match j with
  | none => (read (.inl ())).smulRight (t u) +
      period.comp (ContinuousLinearMap.pi fun i => read (.inr (.inl i)))
  | some j => period.comp (ContinuousLinearMap.pi fun i => read (.inr (.inr (i,j))))

theorem gridComplexLift_none (r : Fin k)
    (z : Fin (Fintype.card (Fin k × Letter I)) → ℂ) :
    gridComplexLift e t u r none z =
      z (Fintype.equivFin (Fin k × Letter I) (r, .inl ())) • t u +
      periodMatrix e t *ᵥ (fun i => z (Fintype.equivFin (Fin k × Letter I) (r, .inr (.inl i)))) := by
  rw [periodMatrix_apply]
  rfl

theorem gridComplexLift_some (r : Fin k) (j : I)
    (z : Fin (Fintype.card (Fin k × Letter I)) → ℂ) :
    gridComplexLift e t u r (some j) z =
      periodMatrix e t *ᵥ (fun i => z (Fintype.equivFin (Fin k × Letter I) (r, .inr (.inr (i,j))))) := by
  rw [periodMatrix_apply]
  rfl

theorem gridComplexLift_gridPoint (p : Fin k → FullGrid I N) (r : Fin k) (j : Option I) :
    gridComplexLift e t u r j (fun i => (gridPoint (fullGridFlatten I N k p) i : ℂ)) =
      gridLog e t u (p r) j := by
  have h (l : Letter I) :
      (gridPoint (fullGridFlatten I N k p) (Fintype.equivFin (Fin k × Letter I) (r,l)) : ℂ) =
        (N : ℂ)⁻¹ * ((fullGridEquiv I N (p r) l).val : ℂ) := by
    rw [gridPoint, fullGridFlatten_index]
    push_cast
    rw [div_eq_inv_mul]
  cases j with
  | none =>
    rw [gridComplexLift_none]
    simp only [h]
    change ((N : ℂ)⁻¹ * ((p r).1.val : ℂ)) • t u +
        periodMatrix e t *ᵥ ((N : ℂ)⁻¹ • (fun i => (((p r).2.1 i).val : ℂ))) = _
    rw [gridLog, smul_add, smul_smul, Matrix.mulVec_smul]
  | some j =>
    rw [gridComplexLift_some]
    simp only [h]
    change periodMatrix e t *ᵥ ((N : ℂ)⁻¹ • (fun i => (((p r).2.2 j i).val : ℂ))) = _
    rw [gridLog, Matrix.mulVec_smul]

end
end Q484.FourierCut
