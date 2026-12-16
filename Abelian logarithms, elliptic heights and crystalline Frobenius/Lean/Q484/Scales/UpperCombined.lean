import Q484.Scales.UpperEnvelope
import Q484.Scales.UpperTolerance
import Q484.Scales.UpperSufficient

namespace Q484.Scales.PaperScale
open Filter

set_option maxRecDepth 4096 in
theorem upper_combined {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k)
    {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ i in atTop,
      let U := (auxU k (m i) : ℝ)
      let W := (m i : ℝ) * smoothR (m i)^C
      let q := upperQ a (m i) (D i)
      let P := precision a (m i) (D i)
      let tol := (2:ℝ)^(-(U^350))
      3 * (q:ℝ) ≤ P ∧
      (∀ t n bits : ℕ, ∀ fieldCost discCost J normG : ℝ,
        fieldCost ≤ W → discCost ≤ W → (t:ℝ) ≤ U^100 → (n:ℝ) ≤ U →
        (bits:ℝ) ≤ W → J ≤ W * Real.log 2 →
        normG = 2 * ((bits : ℝ) * Real.log 2) + (n : ℝ) * (2 * ((bits : ℝ) * Real.log 2) + J) →
        fieldCost + discCost + q + t * (normG / Real.log 2) + q ≤
          (D i:ℝ)^(-a) * 2 * (P/3)) ∧
      (∀ t : ℕ, ∀ N V B ε roundErr : ℝ,
        0 ≤ N → 0 ≤ V → 0 ≤ B → 0 ≤ ε → N ≤ (2:ℝ)^W → V ≤ (2:ℝ)^(U+1) →
        B ≤ (2:ℝ)^W → (t:ℝ) ≤ U^100 → ε ≤ (2:ℝ)^(U - U^400) →
        roundErr ≤ (2:ℝ)^(-(U^380)) →
        (t:ℝ) * V^(t-1) * ε + N * ((2:ℝ)^(-(q:ℝ)) * B^t +
          (2:ℝ)^(P/3) * ((t:ℝ) * B^(t-1) * (2:ℝ)^(-P))) + roundErr ≤ tol) ∧
      ∀ Z z : ℝ, 4 * U^102 ≤ Z → z ≤ U^102 →
        tol < 1 ∧ (3 / Real.log 2) * tol + Z⁻¹ < 1 ∧
        ((3 / Real.log 2) * tol + Z⁻¹) * z ≤ 1 := by
  filter_upwards [h.upper_envelope hk ha C, h.m_top.eventually (eventually_gt_atTop 0),
    h.D_top.eventually (eventually_gt_atTop 0)] with i henv hm hd
  intro U W q P tol
  obtain ⟨hu, h12, _, hcost, hgrid, hq⟩ := henv
  have hw : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (smoothR_pos _).le _)
  have hp : 3 * (q:ℝ) ≤ P := by
    have he := (upperQ_bounds hm hd h12).2
    refine le_trans (b := (m i:ℝ) * (D i:ℝ)^a) ?_ ?_
    · unfold q
      linarith only [he, Nat.cast_nonneg (α := ℝ) (upperQ a (m i) (D i))]
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ D i from hd)) (by linarith)) (Nat.cast_nonneg _)
  have hu' : 8 ≤ U := hu
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro t n bits fc dc J G hf hd' ht hn hb hj he
    exact upper_grid_budget hm hd h12 ((show fc+dc ≤ 2*W by linarith).trans hcost)
      ((grid_norm_budget (by linarith : 1 ≤ U) ht hn hb hj he).trans hgrid)
  · intro t N V B ε roundErr hN hv hb he hN' hv' hb' ht he' hr
    refine upper_error_sufficient hN hv hb he hN' hv' hb' ht he' hr hu' hw hw ?_ hp
    refine le_trans ?_ hq
    change 8 * (W + W * (t:ℝ) + U^350) ≤ 8 * (W + W * U^100 + U^350)
    gcongr
  · intro Z z hz hz'
    have hh : 8 ≤ auxU k (m i) := by exact_mod_cast hu
    exact upper_tolerance hh hz hz'

end Q484.Scales.PaperScale
