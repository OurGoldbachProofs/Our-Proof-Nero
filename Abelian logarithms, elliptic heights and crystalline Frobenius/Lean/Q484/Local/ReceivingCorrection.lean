import Mathlib

namespace Q484.Local

variable {K I J D : Type*} [NormedField K] [Fintype I] [Fintype J]

theorem receiving_sum (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (f : J → K) {B : ℝ} (hb : 0 ≤ B) (h : ∀ j, ‖f j‖ ≤ B) :
    ‖∑ j, f j‖ ≤ B := by
  classical
  suffices ∀ s : Finset J, ‖∑ j ∈ s, f j‖ ≤ B from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (ultra _ _).trans (max_le (h j) ih)

/-- At the receiving place the same correction works for every Taylor
sample. The original bound includes deleted rows, set to zero. The two
coordinate enumerations can be chosen independently at each place. -/
theorem receiving_correction (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (r c : I ≃ J) (original sample : Matrix I I K) (U : Matrix J J K)
    (B ε R H : ℝ) (hb : 0 ≤ B) (hr : 0 ≤ R)
    (hsize : max B ε * R ≤ (2 : ℝ)^H)
    (hU : ∀ i j, ‖U i j‖ ≤ R)
    (ho : ∀ i j, ‖original i j‖ ≤ B)
    (ht : ∀ i j, ‖(original - sample) i j‖ ≤ ε) (i j : I) :
    ‖(sample * U.submatrix r c) i j‖ ≤ (2 : ℝ)^H := by
  rw [Matrix.mul_apply]
  apply receiving_sum ultra _ (by positivity)
  intro k
  have hs : ‖sample i k‖ ≤ max B ε := by
    have h := ultra (original i k) (-((original - sample) i k))
    rw [Matrix.sub_apply, norm_neg, ← sub_eq_add_neg, sub_sub_cancel] at h
    exact h.trans (max_le_max (ho i k) (ht i k))
  rw [norm_mul]
  exact (mul_le_mul hs (hU (r k) (c j)) (norm_nonneg _) (hb.trans (le_max_left _ _))).trans hsize

/-- Interpolation correction I-UV on the unpermuted grid. -/
theorem receiving_factor_bound [DecidableEq J] [Fintype D]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (U : Matrix J D K) (V : Matrix D J K) {R : ℝ} (hr : 0 ≤ R)
    (hu : ∀ i k, ‖U i k‖ ≤ 1) (hv : ∀ k j, ‖V k j‖ ≤ R) (i j : J) :
    ‖(1 - U * V : Matrix J J K) i j‖ ≤ max 1 R := by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  refine (ultra _ _).trans (max_le_max ?_ ?_)
  · by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · rw [norm_neg, Matrix.mul_apply]
    apply receiving_sum ultra _ hr
    intro k
    rw [norm_mul]
    exact (mul_le_mul (hu i k) (hv k j) (norm_nonneg _) zero_le_one).trans (one_mul R).le

end Q484.Local
