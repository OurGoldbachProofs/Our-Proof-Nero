import Q484.Scales.UpperEnvelope
import Q484.Scales.UpperSufficient
import Q484.Scales.UpperTolerance

namespace Q484.MovingCompare
open Q484.Scales Filter Real

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem moving_cost {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ i in atTop,
      let U := (auxU k (m i) : ℝ)
      let W := (m i : ℝ) * smoothR (m i)^C
      let q := upperQ a (m i) (D i)
      let P := precision a (m i) (D i)
      let tol := (2 : ℝ)^(-(U^350))
      let A := 4 * U^102
      8 ≤ U ∧ 0 < q ∧ 0 ≤ P ∧ 0 < A ∧
      (∀ b : ℕ, (b : ℝ) ≤ W → (b : ℝ) * A ≤ q) ∧
      tol < 1 ∧ (3 / log 2) * tol + A⁻¹ < 1 ∧
      (∀ z : ℝ, z ≤ U^102 → ((3 / log 2) * tol + A⁻¹)*z ≤ 1) ∧
      ∀ t : ℕ, (t : ℝ) ≤ U^100 →
      (∀ (s bits : ℕ) (fieldCost discCost normG J : ℝ),
        (s : ℝ) ≤ U → (bits : ℝ) ≤ W → J ≤ W * log 2 →
        normG = 2 * ((bits : ℝ) * log 2) + (s : ℝ) * (2 * ((bits : ℝ) * log 2) + J) →
        fieldCost ≤ W → discCost ≤ W →
        fieldCost + discCost + q + t * (normG / log 2) + q ≤
          (D i : ℝ)^(-a) * 2 * (P / 3)) ∧
      (∀ N V B ε roundErr : ℝ, 0 ≤ N → 0 ≤ V → 0 ≤ B → 0 ≤ ε →
        N ≤ (2 : ℝ)^W → V ≤ (2 : ℝ)^(U+1) → B ≤ (2 : ℝ)^W →
        ε ≤ (2 : ℝ)^(U - U^400) → roundErr ≤ (2 : ℝ)^(-(U^380)) →
        (t : ℝ) * V^(t-1) * ε + N * ((2 : ℝ)^(-(q : ℝ)) * B^t +
          (2 : ℝ)^(P/3) * ((t : ℝ) * B^(t-1) * (2 : ℝ)^(-P))) + roundErr ≤ tol) := by
  filter_upwards [h.upper_envelope hk ha C, h.m_top.eventually (eventually_gt_atTop 0),
    h.D_top.eventually (eventually_gt_atTop 0),
    h.absorb k 4 (↑(102 : ℕ)) C (show 0 < a/2 by linarith)] with i hi hm hd hab
  intro U W q P tol A
  obtain ⟨hu,h12,_,hw2,hgrid,hq⟩ := hi
  have hu1 : 1 ≤ U := by change 8 ≤ U at hu; linarith only [hu]
  have hw : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (smoothR_pos _).le _)
  have hA : 0 < A := mul_pos (by norm_num) (pow_pos (zero_lt_one.trans_le hu1) _)
  have hq0 := (upperQ_bounds hm hd h12).1
  have hqp : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq0
  have hp : 0 ≤ P := by unfold P precision; positivity
  have hug : 8 ≤ auxU k (m i) := by exact_mod_cast hu
  have ht0 := upper_tolerance hug (le_refl A) (le_refl (U^102))
  refine ⟨hu, by exact_mod_cast hqp, hp, hA, ?_, ht0.1, ht0.2.1,
    fun z hz => (upper_tolerance hug (le_refl A) hz).2.2, ?_⟩
  · intro b hb
    rw [Real.rpow_natCast] at hab
    apply (mul_le_mul_of_nonneg_right hb hA.le).trans
    refine le_trans ?_ hq0
    unfold W A U
    linarith only [mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg (α := ℝ) (m i))]
  intro t ht
  constructor
  · intro s bits fieldCost discCost normG J hs hb hj hn hf hd'
    refine upper_grid_budget hm hd h12 ?_ ((grid_norm_budget hu1 ht hs hb hj hn).trans hgrid)
    exact (add_le_add hf hd').trans (by rw [← two_mul]; exact hw2)
  · intro N V B ε roundErr hN hV hB he hn hv hb hε hr
    refine upper_error_sufficient hN hV hB he hn hv hb ht hε hr hu hw hw ?_
      (upperQ_precision hm hd ha h12)
    exact le_trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hw)) le_rfl) (by norm_num)) hq

end Q484.MovingCompare
