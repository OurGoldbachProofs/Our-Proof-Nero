import Q484.Crystal.Generic
import Q484.Main.Anchor

namespace Q484.Crystal
open MvPolynomial
noncomputable section

variable {ι K : Type*} [Field K] [CharZero K]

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
theorem integralShearAnchor (p : MvPolynomial (ι ⊕ (Fin 2 × Fin 2)) ℚ)
    (h : ∃ m : ι → K, ∃ z : Fin 5 → K, aeval (markedEntries m (fiveShears z)) p ≠ 0) :
    ∃ m : ι → ℤ, ∃ z : Fin 5 → ℤ,
      aeval (markedEntries (fun i => (m i : ℂ)) (fiveShears (fun i => (z i : ℂ)))) p ≠ 0 := by
  obtain ⟨m,z,hz⟩ := h
  have hp : aeval (shearVariables ι) p ≠ 0 := by
    intro he
    apply hz
    rw [← evalShearVariables, he, map_zero]
  obtain ⟨a,ha⟩ := Q484.Main.integralAnchor (K := ℂ) _ hp
  refine ⟨fun i => a (.inl i), fun i => a (.inr i), ?_⟩
  rw [← evalShearVariables]
  have he : Sum.elim (fun i : ι => (a (.inl i) : ℂ))
      (fun i : Fin 5 => (a (.inr i) : ℂ)) = fun i => (a i : ℂ) := by
    funext i
    cases i <;> rfl
  rw [he]
  exact ha

end
end Q484.Crystal
