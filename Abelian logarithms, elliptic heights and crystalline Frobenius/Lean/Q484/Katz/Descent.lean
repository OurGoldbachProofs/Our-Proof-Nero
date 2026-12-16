import Mathlib

namespace Q484.Katz

theorem descend_root {F K : Type*} [Field F] [Field K] [Algebra F K]
    [CharZero F] [CharZero K] [IsAlgClosed F] (t d : F) (u : K)
    (h : u ^ 2 - algebraMap F K t * u + algebraMap F K d = 0) :
    ∃ a : F, algebraMap F K a = u := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4 * d) (by decide : 0 < (2 : ℕ))
  have hs := congrArg (algebraMap F K) hr
  simp only [map_pow, map_sub, map_mul, map_ofNat] at hs
  have hz : (algebraMap F K t + algebraMap F K r - 2 * u) *
      (algebraMap F K t - algebraMap F K r - 2 * u) = 0 := by
    linear_combination 4 * h - hs
  rcases mul_eq_zero.mp hz with hp | hm
  · refine ⟨(t + r) / 2, ?_⟩
    rw [map_div₀, map_add, map_ofNat, div_eq_iff (by norm_num : (2 : K) ≠ 0)]
    linear_combination hp
  · refine ⟨(t - r) / 2, ?_⟩
    rw [map_div₀, map_sub, map_ofNat, div_eq_iff (by norm_num : (2 : K) ≠ 0)]
    linear_combination hm

end Q484.Katz
