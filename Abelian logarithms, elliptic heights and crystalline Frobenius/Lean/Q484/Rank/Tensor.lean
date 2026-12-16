import Mathlib

namespace Q484.Rank

noncomputable def rationalTensor (G : Type*) [AddCommGroup G] : G →+ TensorProduct ℤ ℚ G :=
  (TensorProduct.mk ℤ ℚ G 1).toAddMonoidHom

variable {G : Type*} [AddCommGroup G]

theorem rationalTensor_eq_zero_iff (x : G) :
    rationalTensor G x = 0 ↔ ∃ a : ℤ, a ≠ 0 ∧ a • x = 0 := by
  let f := TensorProduct.mk ℤ ℚ G 1
  change f x = 0 ↔ _
  rw [← map_zero f, IsLocalizedModule.eq_iff_exists (nonZeroDivisors ℤ) f]
  constructor
  · rintro ⟨a, ha⟩
    rw [smul_zero] at ha
    exact ⟨a.val, mem_nonZeroDivisors_iff_ne_zero.mp a.property, ha⟩
  · rintro ⟨a, ha, h⟩
    refine ⟨⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha⟩, ?_⟩
    rw [smul_zero]
    exact h

theorem rationalTensor_denominator (x : TensorProduct ℤ ℚ G) :
    ∃ a : ℤ, a ≠ 0 ∧ ∃ y : G, a • x = rationalTensor G y := by
  obtain ⟨⟨y,a⟩, h⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ G 1) x
  exact ⟨a.val, mem_nonZeroDivisors_iff_ne_zero.mp a.property, y, h⟩

end Q484.Rank
