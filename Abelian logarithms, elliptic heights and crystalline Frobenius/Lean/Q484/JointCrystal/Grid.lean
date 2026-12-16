import Q484.Crystal.Generic
import Q484.Main.Anchor

namespace Q484.JointCrystal
open Q484.Crystal
open MvPolynomial
noncomputable section

variable {ι K : Type*} [Field K] [CharZero K]

theorem naturalGridAnchor {ι K : Type*} [Field K] [CharZero K]
    (f : MvPolynomial ι ℚ) (hf : f ≠ 0) :
    ∃ a : ι → ℕ, aeval (fun i => (a i : K)) f ≠ 0 := by
  classical
  by_contra! h
  apply hf
  apply MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  rw [map_zero]
  apply MvPolynomial.funext_set (fun _ => Set.range (fun n : ℕ => (n : K)))
    (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
  intro z hz
  have hh : ∀ i, ∃ n : ℕ, (n : K) = z i := fun i => hz i (Set.mem_univ i)
  choose a ha using hh
  rw [map_zero, ← funext ha, eval_map]
  exact h a


private def shearVariables (ι : Type*) :
    (ι ⊕ (Fin 2 × Fin 2)) → MvPolynomial (ι ⊕ Fin 5) ℚ :=
  let U := fun i : Fin 5 => !![(1 : MvPolynomial (ι ⊕ Fin 5) ℚ), X (.inr i); 0, 1]
  let L := fun i : Fin 5 => !![(1 : MvPolynomial (ι ⊕ Fin 5) ℚ), 0; X (.inr i), 1]
  markedEntries (fun i => X (.inl i)) (U 0 * L 1 * U 2 * L 3 * U 4)

private theorem evalShearVariables (m : ι → K) (z : Fin 5 → K)
    (p : MvPolynomial (ι ⊕ (Fin 2 × Fin 2)) ℚ) :
    aeval (Sum.elim m z) (aeval (shearVariables ι) p) =
      aeval (markedEntries m (fiveShears z)) p := by
  have h : (aeval (Sum.elim m z) : MvPolynomial (ι ⊕ Fin 5) ℚ →ₐ[ℚ] K).comp
      (aeval (shearVariables ι)) = aeval (markedEntries m (fiveShears z)) := by
    ext i
    rcases i with i | ⟨a,b⟩
    · simp [shearVariables, markedEntries]
    · fin_cases a <;> fin_cases b <;>
        simp [shearVariables, markedEntries, fiveShears, upperShear, lowerShear,
          Matrix.mul_apply, Fin.sum_univ_two]
  exact DFunLike.congr_fun h p

/-- A witness over any characteristic-zero field gives one integer sample for
the markings and the five shear parameters simultaneously. -/
theorem naturalShearAnchor (p : MvPolynomial (ι ⊕ (Fin 2 × Fin 2)) ℚ)
    (h : ∃ m : ι → K, ∃ z : Fin 5 → K, aeval (markedEntries m (fiveShears z)) p ≠ 0) :
    ∃ m : ι → ℕ, ∃ z : Fin 5 → ℕ,
      aeval (markedEntries (fun i => (m i : ℂ)) (fiveShears (fun i => (z i : ℂ)))) p ≠ 0 := by
  obtain ⟨m,z,hz⟩ := h
  have hp : aeval (shearVariables ι) p ≠ 0 := by
    intro he
    apply hz
    rw [← evalShearVariables, he, map_zero]
  obtain ⟨a,ha⟩ := naturalGridAnchor (K := ℂ) _ hp
  refine ⟨fun i => a (.inl i), fun i => a (.inr i), ?_⟩
  rw [← evalShearVariables]
  have he : Sum.elim (fun i : ι => (a (.inl i) : ℂ))
      (fun i : Fin 5 => (a (.inr i) : ℂ)) = fun i => (a i : ℂ) := by
    funext i
    cases i <;> rfl
  rw [he]
  exact ha

def gridEntries (ι : Type*) (N : ℕ) (a : ι ⊕ Fin 5 → Fin N) :
    ι ⊕ (Fin 2 × Fin 2) → ℂ :=
  markedEntries (fun i => ((a (.inl i)).val : ℂ))
    (fiveShears (fun i => ((a (.inr i)).val : ℂ)))

theorem fixedGridAnchor [Fintype ι] (p : MvPolynomial (ι ⊕ (Fin 2 × Fin 2)) ℚ)
    (h : ∃ m : ι → K, ∃ B : Matrix (Fin 2) (Fin 2) K,
      B.det = 1 ∧ aeval (markedEntries m B) p ≠ 0) :
    ∃ a : ι ⊕ Fin 5 → ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ b : ι ⊕ Fin 5 → Fin N, (∀ i, (b i).val = a i) ∧
        aeval (gridEntries ι N b) p ≠ 0 := by
  classical
  obtain ⟨m,B,hB,hp⟩ := h
  obtain ⟨z,rfl⟩ := fiveShears_surj B hB
  obtain ⟨u,v,hv⟩ := naturalShearAnchor (K := K) p ⟨m,z,hp⟩
  let a := Sum.elim u v
  refine ⟨a, Finset.univ.sup a + 1, ?_⟩
  intro N hN
  have ha (i : ι ⊕ Fin 5) : a i < N :=
    lt_of_le_of_lt (Finset.le_sup (f := a) (Finset.mem_univ i)) hN
  exact ⟨fun i => ⟨a i, ha i⟩, fun _ => rfl, hv⟩

end
end Q484.JointCrystal

