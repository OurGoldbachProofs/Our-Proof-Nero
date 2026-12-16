import Q484.FourierCut.GridPhysical

namespace Q484.FourierCut
open Q484.Readout Matrix
noncomputable section

theorem node_rank_one_inverse {d : ℕ} (A M : Matrix (Fin d) (Fin d) ℂ)
    (hA : IsUnit A.det) (p : Fin d) (c : ℂ) (hc : c ≠ 0)
    (hcol : ∀ i, A i p = if i = p then c else 0)
    (he : ∀ i, M i p = A i p)
    (hr : ∀ i, i ≠ p → ∀ j, M i j = A i j) :
    M⁻¹ = A⁻¹ - A⁻¹ * (M - A) * A⁻¹ := by
  let R := M - A
  have ha : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ hA
  have hR (i : Fin d) (hi : i ≠ p) (j : Fin d) : R i j = 0 := by
    simp [R, hr i hi j]
  have hi (i : Fin d) (hip : i ≠ p) : A⁻¹ i p = 0 := by
    have h := congrArg (fun T : Matrix (Fin d) (Fin d) ℂ => T i p) ha
    have h' : A⁻¹ i p * c = 0 := by
      simpa [Matrix.mul_apply, hcol, Matrix.one_apply, hip] using h
    exact (mul_eq_zero.mp h').resolve_right hc
  have hz (i : Fin d) (hip : i ≠ p) (j : Fin d) : (A⁻¹ * R) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = p
    · rw [hk, hi i hip, zero_mul]
    · rw [hR k hk, mul_zero]
  have hnil : R * (A⁻¹ * R) = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = p
    · simp [hk, R, he]
    · rw [hz k hk, mul_zero]
  apply Matrix.inv_eq_left_inv
  change (A⁻¹ - A⁻¹ * R * A⁻¹) * M = 1
  conv_lhs => rhs; rw [show M = A + R by unfold R; abel]
  rw [sub_mul, mul_add, ha, mul_add, mul_assoc (A⁻¹ * R) A⁻¹ A, ha,
    mul_one, mul_assoc (A⁻¹ * R) A⁻¹ R, mul_assoc A⁻¹ R (A⁻¹ * R), hnil, mul_zero,
    add_zero, add_sub_cancel_right]

set_option maxHeartbeats 1000000 in
theorem node_inverse {n d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V) :
    let A := shiftBasisMatrix h period t 0
    let M := shiftBasisMatrix h period t mark
    M⁻¹ = A⁻¹ - A⁻¹ * (M - A) * A⁻¹ := by
  intro A M
  let p := h.symm (.inl ())
  have hcol (v : V) (i : Fin d) :
      shiftBasisMatrix h period t v i p =
        if i = p then 2 * Real.pi * Complex.I else 0 := by
    by_cases hi : i = p
    · subst i
      simp [shiftBasisMatrix, shiftDirection, characterDirection, shiftBasisDelta, periodDelta,
        shiftBasisForm, periodForm, shiftBaseFreq, shiftBaseMark, p]
    · unfold p at hi ⊢
      simp [shiftBasisMatrix, shiftDirection, characterDirection, shiftBasisDelta, periodDelta,
        shiftBasisForm, periodForm, shiftBaseFreq, shiftBaseMark, Pi.single_apply, hi, Ne.symm hi]
  refine node_rank_one_inverse A M (shiftBasisMatrix_unit h period t 0) p (2 * Real.pi * Complex.I)
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (hcol 0) (fun i => (hcol mark i).trans (hcol 0 i).symm) ?_
  intro i hi j
  simp only [M, A, shiftBasisMatrix, shiftDirection, Matrix.of_apply, characterDirection,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Pi.single_eq_of_ne (Ne.symm hi), neg_zero, zero_mul, zero_mul]

end
end Q484.FourierCut
