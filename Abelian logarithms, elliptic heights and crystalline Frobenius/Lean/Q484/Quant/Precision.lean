import Mathlib

open Filter Asymptotics
open scoped Topology

namespace Q484.Quant

noncomputable section

def tracePrecision (m D θ a : ℝ) : ℝ := ↑⌈m * D ^ (θ * a / 2)⌉₊

def comparisonPrecision (m D θ a : ℝ) : ℝ := m * D ^ ((1 + θ) * a)

/-- The sampling cutoff is smaller than the auxiliary scale, for any fixed
power of X. Here both logarithms in the scale can use any fixed base b > 1. -/
theorem sampling_le_scale {X : ℕ → ℝ} (hX : Tendsto X atTop atTop)
    {b : ℝ} (hb : 1 < b) (k : ℕ) :
    ∀ᶠ n in atTop, 1 ≤ (↑⌈X n ^ k⌉₊ : ℝ) ∧
      (↑⌈X n ^ k⌉₊ : ℝ) ≤ (2 : ℝ) ^ ((Real.log (X n) / Real.log b) ^ 2) := by
  have hb' := Real.log_pos hb
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim := Real.tendsto_log_atTop.comp hX
  filter_upwards [hX.eventually (eventually_ge_atTop 2),
    hlim.eventually (eventually_ge_atTop (((k : ℝ) + 1) * Real.log b ^ 2 / Real.log 2))]
      with n hx h
  change ((k : ℝ) + 1) * Real.log b ^ 2 / Real.log 2 ≤ Real.log (X n) at h
  have hx' : 0 < X n := by linarith
  have hx1 : 1 ≤ X n := by linarith
  have hk := one_le_pow₀ hx1 (n := k)
  refine ⟨hk.trans (Nat.le_ceil _), ?_⟩
  calc
    _ ≤ X n ^ k + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ X n ^ k)).le
    _ ≤ X n ^ (k + 1) := by
      rw [pow_succ]
      nlinarith
    _ ≤ _ := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2), Nat.cast_add,
        Nat.cast_one, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ htwo] at h
      convert mul_le_mul_of_nonneg_right h (Real.log_nonneg hx1) using 1 <;> ring

private theorem powerSaving {D R : ℕ → ℝ} (hD : Tendsto D atTop atTop)
    (hR : ∀ᶠ n in atTop, 1 ≤ R n)
    (hlog : (fun n => Real.log (R n)) =o[atTop] (fun n => Real.log (D n)))
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Tendsto (fun n => R n ^ k / D n ^ t) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => (D n ^ (t / 2))⁻¹) atTop (𝓝 0) :=
    ( (tendsto_rpow_atTop (half_pos ht)).comp hD).inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hR, hD.eventually (eventually_ge_atTop 1)] with n hr hd
    have hr' : 0 < R n := by linarith
    have hd' : 0 < D n := by linarith
    positivity
  · have hc : 0 < t / 2 / ((k : ℝ) + 1) := by positivity
    filter_upwards [hR, hD.eventually (eventually_ge_atTop 1), hlog.bound hc]
      with n hr hd hb
    have hd' : 0 < D n := by linarith
    have hr' : 0 < R n := by linarith
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hd),
      abs_of_nonneg (Real.log_nonneg hr)] at hb
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)] at hb
    have hpow : R n ^ k ≤ D n ^ (t / 2) := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow, Real.log_rpow hd']
      nlinarith [Real.log_nonneg hr]
    change R n ^ k / D n ^ t ≤ (D n ^ (t / 2))⁻¹
    rw [div_le_iff₀ (by positivity : 0 < D n ^ t)]
    calc
      _ ≤ D n ^ (t / 2) := hpow
      _ = _ := by
        have he : D n ^ t = D n ^ (t / 2) * D n ^ (t / 2) := by
          rw [← Real.rpow_add hd', add_halves]
        rw [he, inv_mul_cancel_left₀ (by positivity : D n ^ (t / 2) ≠ 0)]

/-- Quantitative theorem, change of precision. The three ratios include
the rounding of the trace length and arbitrary fixed powers of U. -/
theorem precision_limits {m D R U : ℕ → ℝ} {θ a : ℝ}
    (hθ : 0 < θ) (ha : 0 < a) (hD : Tendsto D atTop atTop)
    (hm : ∀ᶠ n in atTop, 1 ≤ m n)
    (hU : ∀ᶠ n in atTop, 1 ≤ U n ∧ U n ≤ R n)
    (hlog : (fun n => Real.log (R n)) =o[atTop] (fun n => Real.log (D n)))
    (k : ℕ) :
    Tendsto (fun n => m n * R n ^ k / tracePrecision (m n) (D n) θ a) atTop (𝓝 0) ∧
    Tendsto (fun n => tracePrecision (m n) (D n) θ a /
      (D n ^ (-a) * comparisonPrecision (m n) (D n) θ a)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, m n / (m n + tracePrecision (m n) (D n) θ a) ≤
      D n ^ (-(θ * a / 2))) ∧
    Tendsto (fun n => U n ^ k * (m n / (m n + tracePrecision (m n) (D n) θ a)))
      atTop (𝓝 0) := by
  have ht : 0 < θ * a / 2 := by positivity
  have hR := hU.mono (fun _ h => h.1.trans h.2)
  have hs := powerSaving hD hR hlog ht k
  have htwo : Tendsto (fun n => 2 / D n ^ (θ * a / 2)) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc, pow_zero, mul_one, mul_zero] using
      (powerSaving hD hR hlog ht 0).const_mul (2 : ℝ)
  have bounds : ∀ᶠ n in atTop,
      0 < m n ∧ 0 < D n ∧ 0 < tracePrecision (m n) (D n) θ a ∧
      m n * D n ^ (θ * a / 2) ≤ tracePrecision (m n) (D n) θ a ∧
      tracePrecision (m n) (D n) θ a ≤ 2 * (m n * D n ^ (θ * a / 2)) := by
    filter_upwards [hm, hD.eventually (eventually_ge_atTop 1)] with n hm' hd
    have h1 := one_le_mul_of_one_le_of_one_le hm' (Real.one_le_rpow hd ht.le)
    have hlo := Nat.le_ceil (m n * D n ^ (θ * a / 2))
    have hhi := Nat.ceil_lt_add_one (by linarith : 0 ≤ m n * D n ^ (θ * a / 2))
    unfold tracePrecision
    exact ⟨by linarith, by linarith, by linarith, hlo, by linarith⟩
  have hratio : ∀ᶠ n in atTop, m n / (m n + tracePrecision (m n) (D n) θ a) ≤
      D n ^ (-(θ * a / 2)) := by
    filter_upwards [bounds] with n h
    obtain ⟨hm', hd, hq, hlo, _⟩ := h
    rw [Real.rpow_neg hd.le, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine ⟨?_, ?_, hratio, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
    · filter_upwards [bounds, hR] with n h hr
      obtain ⟨hm', hd, hq, _⟩ := h
      have : 0 < R n := by linarith
      positivity
    · filter_upwards [bounds, hR] with n h hr
      obtain ⟨hm', hd, hq, hlo, _⟩ := h
      have : 0 < R n := by linarith
      rw [div_le_div_iff₀ hq (by positivity), mul_right_comm, mul_comm (R n ^ k)]
      exact mul_le_mul_of_nonneg_right hlo (by positivity)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htwo ?_ ?_
    · filter_upwards [bounds] with n h
      obtain ⟨hm', hd, hq, _⟩ := h
      unfold comparisonPrecision
      positivity
    · filter_upwards [bounds] with n h
      obtain ⟨hm', hd, hq, _, hhi⟩ := h
      unfold comparisonPrecision
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      refine (mul_le_mul_of_nonneg_right hhi (by positivity : 0 ≤ D n ^ (θ * a / 2))).trans_eq ?_
      have he : D n ^ (-a) * D n ^ ((1 + θ) * a) =
          D n ^ (θ * a / 2) * D n ^ (θ * a / 2) := by
        rw [← Real.rpow_add hd, ← Real.rpow_add hd]
        congr 1
        ring
      rw [mul_left_comm (D n ^ (-a)) (m n), he]
      ring
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
    · filter_upwards [bounds, hU] with n h hu
      obtain ⟨hm', hd, hq, _⟩ := h
      have : 0 < U n := by linarith [hu.1]
      positivity
    · filter_upwards [bounds, hU, hratio] with n h hu hb
      obtain ⟨hm', hd, hq, _⟩ := h
      have : 0 < U n := by linarith [hu.1]
      rw [Real.rpow_neg hd.le] at hb
      rw [div_eq_mul_inv (R n ^ k)]
      exact mul_le_mul (pow_le_pow_left₀ this.le hu.2 k) hb (by positivity)
        (pow_nonneg (this.le.trans hu.2) _)

set_option maxRecDepth 4096 in
/-- Numerical inputs for Criterion.selectedTrace. The size argument is
copies * ideal + diam * log₂(card); the two overhead terms are grouped. -/
theorem selected_trace_precision {m U : ℕ} {D θ a tol size delta overhead γ : ℝ}
    (hm : 0 < m) (hu : 2 ≤ (U : ℝ)) (hd : 0 < D)
    (htol : tol * (U : ℝ) ≤ 1)
    (hdecay : (3 / Real.log 2) * tol * (U : ℝ)^104 ≤ 1)
    (hsave : (U : ℝ)^104 ≤ D ^ (θ * a / 2))
    (hs : 0 ≤ size) (hs' : size ≤ (U : ℝ)^102)
    (hg : γ * (1 + γ) * (U : ℝ)^40 = 1) (hg0 : 0 ≤ γ) (hg1 : γ ≤ 1)
    (hcost : 1 + delta * (Real.log 3 / Real.log 2) + overhead ≤ (U : ℝ)^50) :
    0 < ⌈(m : ℝ) * D ^ (θ * a / 2)⌉₊ ∧
    (m : ℝ) * D ^ (θ * a / 2) ≤ tracePrecision m D θ a ∧
    tol < 1 ∧ (3 / Real.log 2) * tol + (D ^ (θ * a / 2))⁻¹ < 1 ∧
    ((3 / Real.log 2) * tol + (D ^ (θ * a / 2))⁻¹) * size ≤ 1 ∧
    1 + delta * (Real.log 3 / Real.log 2) + overhead < (↑(U ^ 100) : ℝ) * γ / 2 := by
  have hu1 : 1 < (U : ℝ) := by linarith
  have hu0 : 0 < (U : ℝ) := by linarith
  have hbound : (3 / Real.log 2) * tol + (D ^ (θ * a / 2))⁻¹ ≤
      2 / (U : ℝ)^104 := by
    have ht := (le_div_iff₀ (by positivity : 0 < (U : ℝ)^104)).mpr hdecay
    have hb := one_div_le_one_div_of_le (by positivity) hsave
    rw [one_div (D ^ (θ * a / 2))] at hb
    exact (add_le_add ht hb).trans_eq (by rw [← add_div]; norm_num)
  have hu2 : 2 < (U : ℝ)^2 := by nlinarith only [hu]
  have hu10 : 4 < (U : ℝ)^10 := by
    calc
      _ < (2 : ℝ)^10 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hu _
  refine ⟨Nat.ceil_pos.mpr (by positivity), Nat.le_ceil _, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    nlinarith only [h, htol, hu]
  · apply hbound.trans_lt
    rw [div_lt_iff₀ (by positivity), one_mul]
    have hp := pow_le_pow_right₀ hu1.le (by decide : 2 ≤ 104)
    exact lt_of_lt_of_le hu2 hp
  · refine (mul_le_mul hbound hs' hs (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul,
      show (104 : ℕ) = 2 + 102 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right hu2.le (by positivity)
  · apply hcost.trans_lt
    push_cast
    have hgg : 1 ≤ 2 * γ * (U : ℝ)^40 :=
      hg.symm.le.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hg0, hg1]) (by positivity))
    have hgt : 4 < (U : ℝ)^10 * (2 * γ * (U : ℝ)^40) :=
      hu10.trans_le (le_mul_of_one_le_right (by positivity) hgg)
    have hmul := mul_lt_mul_of_pos_right hgt (by positivity : 0 < (U : ℝ)^50)
    have he : (U : ℝ)^10 * (2 * γ * (U : ℝ)^40) * (U : ℝ)^50 =
        2 * (U : ℝ)^100 * γ := by ring
    rw [he] at hmul
    linarith only [hmul]

theorem selected_trace_saving {D R U : ℕ → ℝ} {θ a : ℝ}
    (hθ : 0 < θ) (ha : 0 < a) (hD : Tendsto D atTop atTop)
    (hU : ∀ᶠ n in atTop, 1 ≤ U n ∧ U n ≤ R n)
    (hlog : (fun n => Real.log (R n)) =o[atTop] (fun n => Real.log (D n))) :
    ∀ k : ℕ, ∀ᶠ n in atTop, U n ^ k ≤ D n ^ (θ * a / 2) := by
  intro k
  have hR := hU.mono (fun _ h => h.1.trans h.2)
  have hs := powerSaving hD hR hlog (by positivity : 0 < θ * a / 2) k
  filter_upwards [hU, hD.eventually (eventually_gt_atTop 0),
    hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hu hd h
  have h' : R n ^ k / D n ^ (θ * a / 2) < 1 := h
  rw [div_lt_iff₀ (by positivity), one_mul] at h'
  exact (pow_le_pow_left₀ (by linarith [hu.1]) hu.2 k).trans h'.le

/-- A fixed polynomial loss in the auxiliary scale and the full trace
length fit simultaneously inside the changed precision. -/
theorem lift_cost_eventually {m D R U : ℕ → ℝ} {θ a : ℝ}
    (hθ : 0 < θ) (ha : 0 < a) (hD : Tendsto D atTop atTop)
    (hm : ∀ᶠ n in atTop, 1 ≤ m n)
    (hU : ∀ᶠ n in atTop, 1 ≤ U n ∧ U n ≤ R n)
    (hlog : (fun n => Real.log (R n)) =o[atTop] (fun n => Real.log (D n)))
    (k : ℕ) :
    ∀ᶠ n in atTop, m n * R n ^ k + tracePrecision (m n) (D n) θ a ≤
      comparisonPrecision (m n) (D n) θ a := by
  obtain ⟨h₁, h₂, _⟩ := precision_limits hθ ha hD hm hU hlog k
  filter_upwards [hm, hD.eventually (eventually_ge_atTop 1),
    h₁.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    h₂.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hm' hd h1 h2
  have hm0 : 0 < m n := by linarith
  have hd0 : 0 < D n := by linarith
  have hp : 0 < comparisonPrecision (m n) (D n) θ a := by
    unfold comparisonPrecision
    positivity
  have hq : 0 < tracePrecision (m n) (D n) θ a :=
    lt_of_lt_of_le (by positivity : 0 < m n * D n ^ (θ * a / 2)) (Nat.le_ceil _)
  change m n * R n ^ k / tracePrecision (m n) (D n) θ a < 1 at h1
  change tracePrecision (m n) (D n) θ a /
    (D n ^ (-a) * comparisonPrecision (m n) (D n) θ a) < 1 / 2 at h2
  have hsmall := (div_lt_iff₀ hq).mp h1
  have hhalf := (div_lt_iff₀ (by positivity :
    0 < D n ^ (-a) * comparisonPrecision (m n) (D n) θ a)).mp h2
  have hfactor : D n ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd (by linarith)
  have hle := mul_le_mul_of_nonneg_right hfactor hp.le
  linarith only [hsmall, hhalf, hle]

/-- PathLifts.hscale from a bound on the log cost and a normalized
lower bound on the norm of 2^q at a finite place. -/
theorem path_lift_precision {P cost xi δ B normTwoQ : ℝ} {n t q : ℕ}
    (hxi : 0 ≤ xi) (hB : 0 ≤ B)
    (herr : δ ≤ (2 : ℝ) ^ (-P))
    (hcost : xi * (B ^ n * (B ^ (n+1)) ^ t) ≤ (2 : ℝ) ^ cost)
    (hq : cost + q ≤ P)
    (hnorm : (2 : ℝ) ^ (-(q : ℝ)) ≤ normTwoQ) :
    xi * (δ * B ^ n * (B ^ (n+1)) ^ t) ≤ normTwoQ := by
  calc
    _ = δ * (xi * (B ^ n * (B ^ (n+1)) ^ t)) := by ring
    _ ≤ (2 : ℝ) ^ (-P) * (2 : ℝ) ^ cost :=
      mul_le_mul herr hcost (by positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ (-(q : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ _ := hnorm

/-- The good-place cost in SelectCorrected can be bounded before
inserting the common local approximation error. -/
theorem corrected_precision {I : Type*} (s : Finset I) (weight : I → ℝ)
    {P R δ : ℝ} {B D : ℕ}
    (herr : δ ≤ (2 : ℝ) ^ (-(P * R ^ D)))
    (hw : ∀ i ∈ s, 0 ≤ weight i)
    (hcost : ∑ i ∈ s, weight i ≤ (2 : ℝ) ^ (2 * P * R ^ (B - 1))) :
    ∑ i ∈ s, δ * weight i ≤ (2 : ℝ) ^ (-(P * R ^ D) + 2 * P * R ^ (B - 1)) := by
  rw [← Finset.mul_sum, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul herr hcost (Finset.sum_nonneg hw) (by positivity)

end

end Q484.Quant
