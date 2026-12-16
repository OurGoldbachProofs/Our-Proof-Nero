import Mathlib

namespace Q484.Height

/-- The local logarithm need only be injective on a subgroup of finite
index. Taking the valuation of that index gives a common annihilator. -/
theorem local_log_kernel_bound {p : ℕ} [Fact p.Prime] {Y : Type*}
    [AddCommGroup Y] [Module ℤ_[p] Y]
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (H : AddSubgroup Y)
    (finite : H.index ≠ 0) (chart : Set.InjOn log H) :
    ∃ a : ℕ, ∀ y, log y = 0 → (p : ℤ_[p]) ^ a • y = 0 := by
  have hn : (H.index : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr finite
  let u := PadicInt.unitCoeff hn
  have he : (↑u⁻¹ : ℤ_[p]) * (H.index : ℤ_[p]) =
      (p : ℤ_[p]) ^ (H.index : ℤ_[p]).valuation := by
    calc
      _ = (↑u⁻¹ : ℤ_[p]) * (↑u * (p : ℤ_[p]) ^ (H.index : ℤ_[p]).valuation) :=
        congrArg ((↑u⁻¹ : ℤ_[p]) * ·) (PadicInt.unitCoeff_spec hn)
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨(H.index : ℤ_[p]).valuation, fun y hy => ?_⟩
  have hm : H.index • y = 0 :=
    chart (H.nsmul_index_mem y) H.zero_mem (by rw [map_nsmul, hy, smul_zero, map_zero])
  rw [← he, mul_smul, Nat.cast_smul_eq_nsmul, hm, smul_zero]

end Q484.Height
