import Q484.Corners.CosetEntryBound
namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Corners
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

theorem rawPhaseHeight {s n κ m K : ℕ} {a b U P t : ℝ}
    (ht : 1 ≤ t) (hU : 0 ≤ U) (hP : 0 ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : (n:ℝ) ≤ 2^((m:ℝ)*t)) (ha' : a ≤ 2^((m:ℝ)*t)) (hb' : b ≤ 2^((m:ℝ)*t))
    (hs : (s:ℝ) ≤ 2^t) (hc : (κ:ℝ) ≤ 2^t) (hu : U ≤ 2^t) (hp : P ≤ 2^t)
    (hk : (K:ℝ) ≤ 2*m*t) :
    (n:ℝ)^2*a*b*(max 1 ((s:ℝ) * max 1 ((κ:ℝ)*(U*P))))^K ≤
      (2:ℝ)^(12*m*t^2) := by
  have h₂ : (0:ℝ) < 2 := by norm_num
  have h₀ : 0 ≤ t := by linarith
  have h₁ : max 1 ((κ:ℝ)*(U*P)) ≤ (2:ℝ)^(t+(t+t)) := by
    refine max_le (Real.one_le_rpow (by norm_num) (by positivity)) ?_
    rw [Real.rpow_add h₂, Real.rpow_add h₂]
    gcongr
  have h₂' : max 1 ((s:ℝ)*max 1 ((κ:ℝ)*(U*P))) ≤ (2:ℝ)^(t+(t+(t+t))) := by
    refine max_le (Real.one_le_rpow (by norm_num) (by positivity)) ?_
    rw [Real.rpow_add h₂]
    gcongr
  calc
    _ ≤ ((2:ℝ)^(m*t))^2*2^(m*t)*2^(m*t)*(2^(t+(t+(t+t))))^K := by gcongr
    _ = (2:ℝ)^(m*t+(m*t)+m*t+m*t+(t+(t+(t+t)))*K) := by
      simp only [Real.rpow_add h₂, Real.rpow_mul_natCast h₂.le, sq]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hk h₀,
        mul_le_mul_of_nonneg_left ht (show 0 ≤ (m:ℝ)*t by positivity)]

end Q484.Upper
