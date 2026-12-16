import Q484.FourierCut.GridShiftPhase
import Q484.Readout.ShiftStandard

namespace Q484.PositiveSection
open Q484.FourierCut Q484.Readout Q484.Main

theorem registerPhysicalConstants {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V) :
    let M := shiftBasisMatrix (flattenShift n) period t mark
    ∃ (D : Matrix (Fin (Fintype.card (Fin 1 × Letter (Fin n))))
        (Fin (Fintype.card (Fin 1 × Letter (Fin n)))) ℂ) (B : ℝ),
      1 ≤ B ∧ D * M = 1 ∧ (∀ i j, ‖M i j‖ ≤ B) ∧ (∀ i j, ‖D i j‖ ≤ B) := by
  intro M
  let I := Fin (Fintype.card (Fin 1 × Letter (Fin n)))
  obtain ⟨B,hB⟩ := (Set.finite_range
    (fun p : I × I => max ‖M p.1 p.2‖ ‖M⁻¹ p.1 p.2‖)).bddAbove
  have hb (i j : I) : max ‖M i j‖ ‖M⁻¹ i j‖ ≤ B := hB ⟨(i,j),rfl⟩
  refine ⟨M⁻¹, max 1 B, le_max_left _ _,
    Matrix.nonsing_inv_mul _ (shiftBasisMatrix_unit (flattenShift n) period t mark), ?_, ?_⟩
  · intro i j
    exact (le_max_left _ _).trans ((hb i j).trans (le_max_right _ _))
  · intro i j
    exact (le_max_right _ _).trans ((hb i j).trans (le_max_right _ _))

theorem registerPhysicalRoot {K : Type} [Field K] (N : ℕ) [NeZero N] (τ : K →+* ℂ)
    (ζ : K) (hζ : τ ζ = Complex.exp (2 * Real.pi * Complex.I / N)) :
    τ ζ = ZMod.stdAddChar (1 : ZMod N) := by
  rw [hζ]
  by_cases hn : N = 1
  · subst N
    have he := (Complex.isPrimitiveRoot_exp 1 (by decide)).pow_eq_one
    rw [pow_one] at he
    rw [he, Subsingleton.elim (1 : ZMod 1) 0, AddChar.map_zero_eq_one]
  · have hN : 1 < N := by have := NeZero.pos N; omega
    have hval : (1 : ZMod N).val = 1 := by
      simpa only [Nat.cast_one] using (ZMod.val_natCast N 1).trans (Nat.mod_eq_of_lt hN)
    simpa only [hval, pow_one] using shiftStandard (1 : ZMod N)

end Q484.PositiveSection
