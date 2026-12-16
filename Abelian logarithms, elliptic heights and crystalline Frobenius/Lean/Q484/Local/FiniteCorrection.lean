import Q484.Local.ArchCorrection

namespace Q484.Local
variable {K I D : Type*} [NormedField K] [DecidableEq I] [Fintype I]
  [DecidableEq D] [Fintype D] {c : ℕ}

private theorem ultraDot (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (U : Matrix I (Fin c) K) (W : Matrix (Fin c) I K)
    (z : K) (i j : I) (P : ℝ) (hp : 0 ≤ P)
    (hu : ∀ h, ‖U i h‖ ≤ 1) (hw : ∀ h, ‖z‖ * ‖W h j‖ ≤ P) :
    ‖z * (U * W) i j‖ ≤ P := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  suffices ∀ s : Finset (Fin c), ‖∑ k ∈ s, z * (U i k * W k j)‖ ≤ P from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    refine (ultra _ _).trans (max_le ?_ ih)
    rw [norm_mul, norm_mul, mul_left_comm]
    exact (mul_le_mul (hu k) (hw k) (by positivity) zero_le_one).trans (one_mul P).le

/-- B bounds ordinary rows, Y clears the interpolation denominators,
R is the finite-place cost of the global approximation. -/
theorem finite_correction_bound (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (x : I → K) (hx : Function.Injective x)
    (S : Finset I) (hc : S.card ≤ c) (V : Matrix (Fin c) I K)
    (A : Matrix (I × D) (I × D) K)
    (block : ∀ i j : I × D, i.1 ≠ j.1 → A i j = 0)
    (Y B M R : ℝ) (hY : 1 ≤ Y) (hB : 0 ≤ B) (hM : 0 < M) (hR : 0 ≤ R)
    (hu : ∀ i h, ‖rowVandermonde x c i h‖ ≤ 1)
    (hl : ∀ h j, ‖rowLagrange x S c h j‖ ≤ Y)
    (hv : ∀ h j, ‖rowLagrange x S c h j - V h j‖ ≤ R / M)
    (hm : ∀ i a b, ‖A (i,a) (i,b)‖ ≤ M)
    (hb : ∀ i ∉ S, ∀ a b, ‖A (i,a) (i,b)‖ ≤ B)
    (i j : I) (a b : D) :
    ‖(A * (1 - rowTensor D (rowVandermonde x c * V))) (i,a) (j,b)‖ ≤
      max R (B * Y) := by
  have sub (u v : K) : ‖u - v‖ ≤ max ‖u‖ ‖v‖ := by
    simpa only [sub_eq_add_neg, norm_neg] using ultra u (-v)
  have err (h : Fin c) :
      ‖A (i,a) (i,b)‖ * ‖rowLagrange x S c h j - V h j‖ ≤ R :=
    (mul_le_mul (hm i a b) (hv h j) (norm_nonneg _) hM.le).trans
      (by rw [mul_div_cancel₀ _ hM.ne'])
  by_cases hi : i ∈ S
  · have he := (right_factor_rows x hx S c hc V A block).2 i hi a (j,b)
    rw [he, arch_tensor_entry A block]
    exact (ultraDot ultra _ _ _ i j R hR (hu i) err).trans (le_max_left _ _)
  · rw [mul_sub, mul_one, Matrix.sub_apply, arch_tensor_entry A block]
    apply (sub _ _).trans
    apply max_le
    · apply le_trans _ (le_max_right _ _)
      apply le_trans _ (le_mul_of_one_le_right hB hY)
      by_cases e : i = j
      · subst j
        exact hb i hi a b
      rw [block (i,a) (j,b) e, norm_zero]
      exact hB
    · apply ultraDot ultra _ _ _ i j _ (hR.trans (le_max_left _ _)) (hu i)
      intro h
      have hV : ‖V h j‖ ≤ max ‖rowLagrange x S c h j‖
          ‖rowLagrange x S c h j - V h j‖ := by
        simpa using sub (rowLagrange x S c h j) (rowLagrange x S c h j - V h j)
      refine (mul_le_mul_of_nonneg_left hV (norm_nonneg _)).trans ?_
      rcases le_total ‖rowLagrange x S c h j‖ ‖rowLagrange x S c h j - V h j‖ with hle|hle
      · rw [max_eq_right hle]
        exact (err h).trans (le_max_left _ _)
      · rw [max_eq_left hle]
        exact (mul_le_mul (hb i hi a b) (hl h j) (norm_nonneg _) hB).trans (le_max_right _ _)

end Q484.Local
