import Mathlib

namespace Q484.Spectral
open Real Finset

variable {I : Type} [Fintype I]

/-- The first symbol is the main term. The other two are corrections. -/
def correctionCount (w : I → Fin 3) := (univ.filter fun i => w i ≠ 0).card

private noncomputable def letterWeight (v : ℝ) (j : Fin 3) :=
  if j = 0 then 1-v else v/2

private theorem weightProduct (w : I → Fin 3) (v : ℝ) :
    (∏ i, letterWeight v (w i)) =
      (v/2)^correctionCount w * (1-v)^(Fintype.card I - correctionCount w) := by
  classical
  rw [← prod_filter_mul_prod_filter_not univ (fun i => w i ≠ 0)]
  have hc : (univ.filter fun i => ¬ w i ≠ 0).card =
      Fintype.card I - correctionCount w := by
    have h := card_filter_add_card_filter_not (s := univ) (fun i => w i ≠ 0)
    unfold correctionCount
    rw [card_univ] at h
    omega
  congr 1
  · unfold correctionCount
    rw [← prod_const]
    exact prod_congr rfl fun i hi => ite_eq_right (mem_filter.mp hi).2
  · rw [← hc, ← prod_const]
    exact prod_congr rfl fun i hi => ite_eq_left (not_not.mp (mem_filter.mp hi).2)

/-- Lines 5194–5200. A fixed correction count suffices. Subfamilies fixing
the two individual correction multiplicities satisfy the same bound. -/
theorem sweepPatterns (W : Finset (I → Fin 3)) (k : ℕ) (hk : k ≤ Fintype.card I)
    (hw : ∀ w ∈ W, correctionCount w = k) (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hfrac : (k : ℝ) = Fintype.card I * v) :
    (W.card : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card I : ℝ) *
      ((-((1-v) * log (1-v)) - v * log v) / log 2 + v)) := by
  classical
  let n := Fintype.card I
  let p := (v/2)^k * (1-v)^(n-k)
  have hm : (W.card : ℝ) * p ≤ 1 := by
    calc
      _ = ∑ w ∈ W, ∏ i, letterWeight v (w i) := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun w h => by rw [weightProduct, hw w h]
      _ ≤ ∑ w : I → Fin 3, ∏ i, letterWeight v (w i) := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro w _ _
        apply prod_nonneg
        intro i _
        unfold letterWeight
        split <;> linarith
      _ = ∏ _i : I, ∑ j : Fin 3, letterWeight v j :=
        (Fintype.prod_sum (fun _ : I => fun j : Fin 3 => letterWeight v j)).symm
      _ = 1 := prod_eq_one fun _ _ => by
        rw [Fin.sum_univ_three]
        norm_num [letterWeight]
        <;> ring
  have hn : ((n-k : ℕ) : ℝ) = n * (1-v) := by
    rw [Nat.cast_sub hk, hfrac]
    unfold n
    ring
  have hp : 0 < p := by
    apply mul_pos
    · rcases hv.eq_or_lt with h | h
      · have hz : k = 0 := by simpa [← h] using hfrac
        simp [hz]
      · positivity
    · rcases hv'.eq_or_lt with h | h
      · have hz : n-k = 0 := by simpa [h] using hn
        simp [hz]
      · exact pow_pos (sub_pos.mpr h) _
  have hlog : v * log (v/2) = v * (log v - log 2) := by
    by_cases hz : v = 0
    · simp [hz]
    · rw [Real.log_div hz (by norm_num)]
  have hl : log p = n * (v * (log v - log 2) + (1-v)*log (1-v)) := by
    unfold p at hp ⊢
    rw [Real.log_mul (left_ne_zero_of_mul hp.ne') (right_ne_zero_of_mul hp.ne'),
      Real.log_pow, Real.log_pow, hn, hfrac]
    change (n : ℝ) * v * _ + _ = _
    rw [mul_assoc, hlog]
    ring
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine ((le_div_iff₀ hp).mpr hm).trans ?_
  rw [one_div, ← Real.exp_log hp, ← Real.exp_neg]
  apply le_of_eq
  congr 1
  rw [hl]
  unfold n
  field_simp
  <;> ring

end Q484.Spectral
