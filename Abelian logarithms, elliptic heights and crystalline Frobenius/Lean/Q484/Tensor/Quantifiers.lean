import Q484.Tensor.Precision
import Q484.Tensor.Comparison

namespace Q484.Tensor
open Filter Asymptotics

-- The node family, distances and perturbations are fixed before c.
-- Only localization and the resulting errors vary with the cutoff T.
theorem compression_uniform {ι : Type*} {l : Filter ι} (Node : ι → Type*)
    (m D R : ι → ℝ) (a lossExponent : ℝ)
    (dist perturb : (i : ι) → Node i → ℝ)
    (loss localize err : ℝ → (i : ι) → Node i → ℝ)
    (hm : Tendsto m l atTop) (hR : Tendsto R l atTop)
    (hp : ∀ᶠ i in l, 1 ≤ m i * D i ^ (2 * a) ∧ 0 < D i)
    (hr : (fun i => Real.log (R i)) =o[l] (fun i => Real.log (D i)))
    (hd : (fun i => Real.log (D i)) =o[l] (fun i => Real.log (m i)))
    (hx : ∀ᶠ i in l, ∀ j, dist i j ≤ (2 : ℝ) ^ (-(m i ^ 4)))
    (hy : ∀ᶠ i in l, ∀ j, perturb i j ≤ (2 : ℝ) ^ (-(m i ^ 2)))
    (hb : ∀ T : ℝ, 0 < T → ∀ᶠ i in l, ∀ j,
      loss T i j ≤ m i * D i ^ (2 * a) * R i ^ lossExponent ∧
      localize T i j ≤ (2 : ℝ) ^ (-(m i * D i ^ (2 * a) * R i ^ T)) ∧
      err T i j ≤ (dist i j + perturb i j + localize T i j) * (2 : ℝ) ^ loss T i j) :
    ∀ c : ℝ, 0 < c → ∃ T : ℝ, c + 1 < T ∧ lossExponent + 1 < T ∧
      ∀ᶠ i in l, ∀ j, err T i j ≤
        (2 : ℝ) ^ (-(m i * D i ^ (2 * a) * R i ^ c)) := by
  intro c hc
  let T := max c lossExponent + 2
  have htc : c + 1 < T := by unfold T; linarith [le_max_left c lossExponent]
  have htl : lossExponent + 1 < T := by unfold T; linarith [le_max_right c lossExponent]
  refine ⟨T, htc, htl, ?_⟩
  have hpos : ∀ᶠ i in l, 0 < D i ∧ 0 < R i := by
    filter_upwards [hp, tendsto_atTop.1 hR 4] with i hi h
    exact ⟨hi.2, by linarith⟩
  have he := (precision_four_tests m D R (fun i => (2 : ℝ) ^ (-(m i ^ 4))) a
    hm hpos hr hd (Eventually.of_forall fun _ => le_rfl)).2 T
  filter_upwards [hp, tendsto_atTop.1 hR 4, hx, hy, hb T (by linarith), he,
    precision_growth m D R a T hm hpos hr hd] with i hi hri hxi hyi hbi hei hgi
  intro j
  obtain ⟨hl, hz, herr⟩ := hbi j
  have h1 : 1 ≤ R i := by linarith
  have hP := hi.1
  have hmul : ∀ u : ℝ, u ≤ T - 1 →
      m i * D i ^ (2 * a) * R i ^ u ≤ m i * D i ^ (2 * a) * R i ^ (T - 1) :=
    fun _ hu => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 hu)
      (zero_le_one.trans hP)
  have hone := hmul 0 (by linarith)
  rw [Real.rpow_zero, mul_one] at hone
  have hbudget : m i * D i ^ (2 * a) * R i ^ c + loss T i j + 2 ≤
      m i * D i ^ (2 * a) * R i ^ T := by
    have hprod := mul_le_mul_of_nonneg_left hri
      (zero_le_one.trans (hP.trans hone))
    rw [show R i ^ T = R i ^ (T - 1) * R i by
      have h := Real.rpow_add (show 0 < R i by linarith) (T - 1) 1
      rw [sub_add_cancel, Real.rpow_one] at h
      exact h]
    linarith [hmul c (by linarith), hmul lossExponent (by linarith)]
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (neg_le_neg hbudget)
  exact herr.trans (compression_error _ _ _ _ _
    ((hxi j).trans (hei.trans hpow))
    ((hyi j).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (neg_le_neg hgi)).trans hpow)) (hz.trans hpow))

-- Line 594, with K = w √b.
theorem perturbation_precision {ι : Type*} {l : Filter ι} (m : ι → ℝ)
    (K : ℝ) (hm : Tendsto m l atTop) :
    ∀ᶠ i in l, K * m i * (2 : ℝ) ^ (-(2 * m i ^ 3)) ≤ (2 : ℝ) ^ (-(m i ^ 2)) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [tendsto_atTop.1 hm 1, tendsto_atTop.1 hm (K / Real.log 2)] with i hi hk
  have hmi : 0 ≤ m i := zero_le_one.trans hi
  have hkm : K * m i ≤ (2 : ℝ) ^ (m i ^ 2) := by
    rw [Real.rpow_def_of_pos h2]
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hl).1 hk) hmi
    linarith [Real.add_one_le_exp (Real.log 2 * m i ^ 2)]
  refine (mul_le_mul_of_nonneg_right hkm (Real.rpow_nonneg h2.le _)).trans ?_
  rw [← Real.rpow_add h2]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg (m i))]

end Q484.Tensor
