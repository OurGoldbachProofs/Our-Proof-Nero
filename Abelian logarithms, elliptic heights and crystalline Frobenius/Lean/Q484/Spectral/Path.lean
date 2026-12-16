import Mathlib

namespace Q484.Spectral

open Real

/- Lines 4827–4832. Station i has coordinates (x i, 2η x i).
   The edge at index n ends at (1,0). -/
def stationProjection (x : ℕ → ℝ) (n i : ℕ) : ℝ :=
  if i = n then 1 - x i else x (i + 1) - x i

noncomputable def stationLength (x : ℕ → ℝ) (η : ℝ) (n i : ℕ) : ℝ :=
  if i = n then sqrt ((1 - x i)^2 + (0 - 2 * η * x i)^2)
  else sqrt ((x (i + 1) - x i)^2 + (2 * η * x (i + 1) - 2 * η * x i)^2)

theorem stationLengthBefore {x : ℕ → ℝ} {n i : ℕ} (η : ℝ)
    (h : i < n) (hm : x i ≤ x (i + 1)) :
    stationLength x η n i = (x (i + 1) - x i) * sqrt (1 + 4 * η^2) := by
  rw [stationLength, ite_eq_right h.ne]
  rw [show (x (i + 1) - x i)^2 + (2 * η * x (i + 1) - 2 * η * x i)^2 =
    (x (i + 1) - x i)^2 * (1 + 4 * η^2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hm)]

theorem stationLengthLast {x : ℕ → ℝ} {n : ℕ} (η : ℝ) (hn : x n = 1 / 2) :
    stationLength x η n n = 1 / 2 * sqrt (1 + 4 * η^2) := by
  rw [stationLength, ite_eq_left rfl, hn]
  rw [show (1 - (1 : ℝ) / 2)^2 + (0 - 2 * η * (1 / 2))^2 =
    (1 / 2 : ℝ)^2 * (1 + 4 * η^2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]

theorem stationProjectionSum (x : ℕ → ℝ) (n : ℕ) (h0 : x 0 = 0) :
    ∑ i ∈ Finset.range (n + 1), stationProjection x n i = 1 := by
  rw [Finset.sum_range_succ, show stationProjection x n n = 1 - x n by
    simp [stationProjection]]
  have he : ∑ i ∈ Finset.range n, stationProjection x n i =
      ∑ i ∈ Finset.range n, (x (i + 1) - x i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact ite_eq_right (Finset.mem_range.mp hi).ne
  rw [he, Finset.sum_range_sub, h0]
  ring

theorem stationLengthSum (x : ℕ → ℝ) (n : ℕ) (η γ : ℝ)
    (h0 : x 0 = 0) (hn : x n = 1 / 2) (hm : ∀ i < n, x i ≤ x (i + 1))
    (hg : γ = (sqrt (1 + 4 * η^2) - 1) / 2) :
    ∑ i ∈ Finset.range (n + 1), stationLength x η n i = 1 + 2 * γ := by
  rw [Finset.sum_range_succ, stationLengthLast η hn]
  have he : ∑ i ∈ Finset.range n, stationLength x η n i =
      ∑ i ∈ Finset.range n, (x (i + 1) - x i) * sqrt (1 + 4 * η^2) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact stationLengthBefore η (Finset.mem_range.mp hi) (hm i (Finset.mem_range.mp hi))
  rw [he, ← Finset.sum_mul, Finset.sum_range_sub, hn, h0, hg]
  ring

theorem stationLengthBounds {x : ℕ → ℝ} {n i : ℕ} {η : ℝ}
    (h : i < n) (hm : x i ≤ x (i + 1)) (hd : x (i + 1) - x i ≤ 1)
    (hp : 0 ≤ η) :
    stationProjection x n i ≤ stationLength x η n i ∧
    stationLength x η n i - stationProjection x n i ≤ 2 * η := by
  rw [stationLengthBefore η h hm, stationProjection, ite_eq_right h.ne]
  have hs := Real.sq_sqrt (show 0 ≤ 1 + 4 * η^2 by positivity)
  have hn := Real.sqrt_nonneg (1 + 4 * η^2)
  have hl : 1 ≤ sqrt (1 + 4 * η^2) := by nlinarith [sq_nonneg η]
  have hu : sqrt (1 + 4 * η^2) ≤ 1 + 2 * η := by nlinarith
  constructor
  · exact le_mul_of_one_le_right (sub_nonneg.mpr hm) hl
  · nlinarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hm),
      mul_le_mul_of_nonneg_right hd hp]

end Q484.Spectral
