import Q484.Scales.Paper

namespace Q484.Criterion
open Q484.Scales Filter

theorem discScalar {Y N : ℕ} {u size m R A c P : ℝ}
    (hm : 1 ≤ m) (hr : 1 ≤ R) (hu : 0 ≤ u) (hur : u ≤ R)
    (hy : (Y:ℝ)+2 ≤ R) (hn : 2*((N:ℝ)+1) ≤ R)
    (hc : max A 0 + 2 ≤ c) (hp : m*R^c ≤ P)
    (hs : 0 ≤ size) (hsize : size ≤ m*R^A) :
    (N:ℝ)*Y ≤ (2:ℝ)^P ∧
    (u + size * ((Y:ℝ)+1)) * ((N:ℝ)+1) ≤ 9*P ∧
    (u + size * ((Y:ℝ)+1)) * N ≤ m*R^c := by
  have hr0 : 0 < R := zero_lt_one.trans_le hr
  have hm0 : 0 ≤ m := zero_le_one.trans hm
  have hb : 1 ≤ m*R^(max A 0) :=
    one_le_mul_of_one_le_of_one_le hm (Real.one_le_rpow hr (le_max_right _ _))
  have hs' : size ≤ m*R^(max A 0) :=
    hsize.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (le_max_left _ _)) hm0)
  have hbound : m*R^(max A 0)*R^2 ≤ m*R^c := by
    rw [mul_assoc, ← Real.rpow_two, ← Real.rpow_add hr0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr hc) hm0
  have hmn : (N:ℝ)*Y ≤ P := by
    refine le_trans ?_ (hbound.trans hp)
    apply le_trans _ (le_mul_of_one_le_left (sq_nonneg _) hb)
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (Nat.cast_nonneg _) hr0.le
  have hmain : (u + size * ((Y:ℝ)+1)) * ((N:ℝ)+1) ≤ m*R^c := by
    have hu' := hur.trans (le_mul_of_one_le_left hr0.le hb)
    have hsy : size * ((Y:ℝ)+1) ≤ m*R^(max A 0)*R :=
      mul_le_mul hs' (by linarith) (by positivity) (zero_le_one.trans hb)
    calc
      _ ≤ (2*(m*R^(max A 0)*R))*((N:ℝ)+1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = m*R^(max A 0)*R*(2*((N:ℝ)+1)) := by ring
      _ ≤ m*R^(max A 0)*R*R := mul_le_mul_of_nonneg_left hn (by positivity)
      _ ≤ m*R^c := by rw [mul_assoc _ R R, ← sq]; exact hbound
  refine ⟨?_,by linarith [show 0 ≤ P from le_trans (by positivity) hmn],
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hmain⟩
  have hpow : ((N*Y:ℕ):ℝ) ≤ (2:ℝ)^(N*Y) := by exact_mod_cast (Nat.lt_two_pow_self (n := N*Y)).le
  rw [← Real.rpow_natCast, Nat.cast_mul] at hpow
  exact hpow.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hmn)

end Q484.Criterion
