import Mathlib

namespace Q484.Mixed

/- D is the additive disk, U the group of local units (or a product of
such groups). The disk element d represents log α / N. -/
variable {D U : Type*} [AddCommGroup D] [CommGroup U]

theorem diskExp_pow (E : D →+ Additive U) (d : D) (N : ℕ) :
    (E d).toMul ^ N = (E (N • d)).toMul := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, succ_nsmul, map_add]
    rfl

theorem diskExp_zpow (E : D →+ Additive U) (d : D) (j : ℤ) :
    (E d).toMul ^ j = (E (j • d)).toMul := by
  cases j with
  | ofNat n => simp
  | negSucc n =>
    rw [zpow_negSucc, diskExp_pow, negSucc_zsmul, map_neg]
    rfl

theorem split_power (E : D →+ Additive U) (d : D) (N : ℕ) (j : ℤ)
    {α : U} (hα : (E (N • d)).toMul = α) :
    (E (j • d)).toMul ^ N = α ^ j := by
  rw [diskExp_pow, smul_comm N j d, ← diskExp_zpow, hα]

/-- The torsion label is unique, including for negative rows. -/
theorem receiving_split (E : D →+ Additive U) (d : D) (N : ℕ) (j : ℤ)
    {α y : U} (hα : (E (N • d)).toMul = α) (hy : y ^ N = α ^ j) :
    ∃! ζ : U, ζ ^ N = 1 ∧ y = ζ * (E (j • d)).toMul := by
  refine ⟨y / (E (j • d)).toMul, ⟨?_, (div_mul_cancel _ _).symm⟩, ?_⟩
  · rw [div_pow, hy, split_power E d N j hα, div_self']
  · intro ζ h
    rw [h.2, mul_div_cancel_right]

/-- Changing the reference division point from b to the exponential
changes every label by the same torsion element raised to the row index. -/
theorem receiving_relabel (E : D →+ Additive U) (d : D) (N : ℕ)
    {α b : U} (hα : (E (N • d)).toMul = α) (hb : b ^ N = α) :
    ∃ δ : U, δ ^ N = 1 ∧ ∀ (j : ℤ) (ζ : U), ζ ^ N = 1 →
      (ζ * δ ^ j) ^ N = 1 ∧
      ζ * b ^ j = (ζ * δ ^ j) * (E (j • d)).toMul := by
  have ht : (b / (E d).toMul) ^ N = 1 := by
    rw [div_pow, hb, diskExp_pow, hα, div_self']
  refine ⟨b / (E d).toMul, ht, ?_⟩
  intro j ζ hζ
  constructor
  · rw [mul_pow, hζ, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm j,
        zpow_mul, zpow_natCast, ht, one_zpow]
  · rw [← diskExp_zpow, div_zpow, mul_assoc, div_mul_cancel]

end Q484.Mixed
