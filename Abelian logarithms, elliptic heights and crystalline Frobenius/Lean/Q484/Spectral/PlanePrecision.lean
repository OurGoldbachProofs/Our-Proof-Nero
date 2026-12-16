import Q484.Spectral.Identity

namespace Q484.Spectral
open Real

theorem planePrecision {s d t : ℕ} (hd : 0 < d) (a tol Dhalf M : ℝ)
    (hm : 1 ≤ M) (ht : 0 ≤ tol)
    (hsize : a * (t * (3 * (s : ℝ) + 2 * (log d / log 2))) ≤ M)
    (htol : tol * (12 * M) ≤ log 2) (hD : 4 * M ≤ Dhalf) :
    (3 / log 2) * tol + Dhalf⁻¹ < 1 ∧
    ((3 / log 2) * tol + Dhalf⁻¹) *
      (2 * (a * (log (Fintype.card (ChainEntries s d t)) / log 2))) ≤ 1 := by
  have hp : 0 < M := zero_lt_one.trans_le hm
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have hd' : 0 < Dhalf := lt_of_lt_of_le (by positivity) hD
  have h1 : 3 / log 2 * tol * (2 * M) ≤ 1 / 2 := by
    field_simp
    linarith only [htol]
  have h2 : Dhalf⁻¹ * (2 * M) ≤ 1 / 2 := by
    field_simp
    linarith only [hD]
  have h3 : (3 / log 2 * tol + Dhalf⁻¹) * (2 * M) ≤ 1 := by
    rw [add_mul]
    linarith only [h1, h2]
  constructor
  · exact lt_of_mul_lt_mul_right (h3.trans_lt (by linarith only [hm] :
      (1 : ℝ) < 1 * (2 * M))) (by positivity)
  · rw [log_chainEntries s d t hd]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsize
      (by norm_num : (0 : ℝ) ≤ 2)) (by positivity)).trans h3

end Q484.Spectral
