import Mathlib

namespace Q484.Spectral
open Real

private theorem entropyTangent (x u : ℝ) (hx : 0 ≤ x) (hu : 0 < u) :
    -(x * log x) ≤ u - x - x * log u := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa using hu.le
  have hh := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos hu h)) h.le
  rw [Real.log_div hu.ne' h.ne', sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at hh
  linarith only [hh]

/-- Splitting one mass into two types adds at most one bit per unit
of that mass. Both zero types are included via Real.log 0 = 0. -/
theorem entropySplit (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (-(a * log a) - b * log b) / log 2 ≤
      -((a+b) * log (a+b)) / log 2 + (a+b) := by
  by_cases hz : a+b = 0
  · have h : a = 0 := by linarith
    have k : b = 0 := by linarith
    simp [h, k]
  have hp : 0 < (a+b)/2 := half_pos (lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hz))
  have h := entropyTangent a _ ha hp
  have k := entropyTangent b _ hb hp
  rw [Real.log_div hz (by norm_num)] at h k
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (Real.log_pos (by norm_num))]
  linarith only [h,k]

/-- Appendix B.1 from ATG Theorem 8.1 at k=2. A is the diameter
times the binary logarithm of the total array size. -/
theorem planarOfATG (w P M A L δ a b E G : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : a+b ≤ 2/3)
    (hM : 0 ≤ M) (hP : P ≤ M) (he : E ≤ A-w) (hg : G ≤ A-w)
    (hd : 0 ≤ δ) (hl : δ ≤ L)
    (atg : (1-(a+b))*(w-P) ≤ a*E + b*G +
      δ*((-((1-(a+b))*log (1-(a+b))) - a*log a - b*log b)/log 2)) :
    w ≤ M + (a+b)*A + L*((-((1-(a+b))*log (1-(a+b))) -
      (a+b)*log (a+b))/log 2 + (a+b)) := by
  have hn (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) : x * log x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hx (Real.log_nonpos hx hu)
  have hh : 0 ≤ (-((1-(a+b))*log (1-(a+b))) -
      (a+b)*log (a+b))/log 2 + (a+b) := by
    apply add_nonneg _ (add_nonneg ha hb)
    apply div_nonneg _ (Real.log_pos (by norm_num)).le
    linarith only [hn (1-(a+b)) (by linarith) (by linarith),
      hn (a+b) (by linarith) (by linarith)]
  have hs : (-((1-(a+b))*log (1-(a+b))) - a*log a - b*log b)/log 2 ≤
      (-((1-(a+b))*log (1-(a+b))) - (a+b)*log (a+b))/log 2 + (a+b) := by
    have h := entropySplit a b ha hb
    simp only [sub_div, neg_div] at h ⊢
    linarith only [h]
  have hcost := (mul_le_mul_of_nonneg_left hs hd).trans (mul_le_mul_of_nonneg_right hl hh)
  linarith only [atg, hcost, mul_le_mul_of_nonneg_left he ha, mul_le_mul_of_nonneg_left hg hb,
    mul_le_mul_of_nonneg_left hP (show 0 ≤ 1-(a+b) by linarith),
    mul_nonneg (add_nonneg ha hb) hM]

end Q484.Spectral
