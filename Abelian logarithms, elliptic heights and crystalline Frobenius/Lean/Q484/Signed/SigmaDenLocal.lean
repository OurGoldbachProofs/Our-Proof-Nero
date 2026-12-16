import Mathlib

namespace Q484.Signed

theorem sigma_den_local {K : Type*} [NormedField K] (N D x d : K)
    (hD : D ≠ 0) (hx : x = N / D)
    (reduced : max ‖N‖ ‖D‖ = 1)
    (den : max 1 ‖x‖ * ‖d‖^2 = 1) :
    ‖d‖^2 = ‖D‖ := by
  have hd : 0 < ‖D‖ := norm_pos_iff.mpr hD
  have h : max 1 ‖x‖ * ‖D‖ = 1 := by
    rw [max_mul_of_nonneg _ _ hd.le,one_mul,hx,norm_div,div_mul_cancel₀ _ hd.ne',max_comm]
    exact reduced
  exact mul_left_cancel₀ (lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) ‖x‖)).ne' (den.trans h.symm)

local instance denLocalPrime (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

theorem sigma_den_quotient (q : Nat.Primes) (N R x : ℚ) (n d d' : ℕ)
    (hr : R ≠ 0) (hd : d ≠ 0) (hx : x = N / ((d : ℚ)^(2*n) * R))
    (reduced : max ‖(N : ℚ_[q.val])‖ ‖(d : ℚ_[q.val])^(2*n) * (R : ℚ_[q.val])‖ = 1)
    (den : max 1 ‖(x : ℚ_[q.val])‖ * ‖(d' : ℚ_[q.val])‖^2 = 1) :
    ‖(d' : ℚ_[q.val])‖^2 = ‖(R : ℚ_[q.val])‖ * ‖(d : ℚ_[q.val])‖^(2*n) := by
  have hD : (d : ℚ_[q.val])^(2*n) * (R : ℚ_[q.val]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hd)) (Rat.cast_ne_zero.mpr hr)
  have he : (x : ℚ_[q.val]) = (N : ℚ_[q.val]) / ((d : ℚ_[q.val])^(2*n) * (R : ℚ_[q.val])) := by
    rw [hx]
    push_cast <;> rfl
  rw [sigma_den_local _ _ _ _ hD he reduced den,norm_mul,norm_pow,mul_comm]

end Q484.Signed

