import Q484.Scales.Dyadic
import Q484.Smooth.SliceDimension

namespace Q484.TraceNext
open Q484.Scales Q484.Smooth Real Filter Asymptotics
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

/-- Logarithmic loss in retaining equal dyadic fibres. -/
theorem grid_dimension_loss {N s : ℕ} {R : ℝ}
    (hr : 2 ≤ R) (hl : (2:ℝ)^s * R^20 ≤ N)
    (hu : logb 2 ((N:ℝ) / R^20) ≤ (s:ℝ) + 1) :
    let q := ((N / 2^s : ℕ) : ℝ)
    0 < q ∧ log (N:ℝ) ≤ (s:ℝ)*log 2 + log q + 1/R ∧ log q ≤ 21 * log R := by
  intro q
  have hr0 : 0 < R := by linarith
  have hn : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hl
  have h2 : 0 < (2:ℝ)^s := by positivity
  have hq : (2:ℝ)^s * q ≤ N := by unfold q; exact_mod_cast Nat.mul_div_le N (2^s)
  have hq' : (N:ℝ) ≤ (2:ℝ)^s * (q+1) := by
    unfold q
    have hmod := Nat.mod_lt N (by positivity : 0 < 2^s)
    have hsum := Nat.mod_add_div N (2^s)
    exact_mod_cast (show N ≤ 2^s * (N / 2^s + 1) by rw [mul_add, mul_one]; omega)
  have hrq : R ≤ q := by
    have h1 := le_of_mul_le_mul_left (hl.trans hq') h2
    have h3 : R^2 ≤ R^20 := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith
  have hq0 := hr0.trans_le hrq
  have hn' := log_le_log hn hq'
  rw [log_mul h2.ne' (by positivity), log_pow] at hn'
  have hx := log_le_sub_one_of_pos (show 0 < (q+1)/q by positivity)
  rw [log_div (by positivity) hq0.ne', add_div, div_self hq0.ne'] at hx
  refine ⟨hq0, by linarith [one_div_le_one_div_of_le hr0 hrq], ?_⟩
  have ha := log_le_log (mul_pos h2 hq0) hq
  rw [log_mul h2.ne' hq0.ne', log_pow] at ha
  rw [logb, div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)),
    log_div hn.ne' (by positivity), log_pow] at hu
  norm_num at hu
  linarith [log_le_log (by norm_num : (0:ℝ) < 2) hr]

theorem original_dimension_error {M D : ℕ → ℕ} (h : PaperScale M D)
    {k : ℕ} (hk : 0 < k) (c : ℝ) :
    (fun i => (auxU k (M i):ℝ) / smoothR (M i)) =o[atTop]
      (fun i => (auxU k (M i):ℝ)^(-c)) := by
  refine isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [(h.U_R k (c+1) one_pos).def hε,
    ((U_top hk).comp h.m_top).eventually (eventually_gt_atTop 0)] with i he hi
  have hp : 0 < (auxU k (M i):ℝ) := Nat.cast_pos.mpr hi
  have hr := smoothR_pos (M i)
  simp only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (rpow_pos_of_pos hp c)), rpow_one,
    abs_of_pos hr, abs_of_pos (div_pos hp hr), rpow_add hp, rpow_neg hp.le,
    abs_of_pos (mul_pos (rpow_pos_of_pos hp c) hp)] at he ⊢
  rw [← div_eq_mul_inv, div_le_div_iff₀ hr (rpow_pos_of_pos hp c), mul_comm]
  exact he

/-- The actual dyadic label count of line 521. The passive register
bound is stated separately because its proof uses the jet construction. -/
theorem slice_grid_dimensions {M D : ℕ → ℕ} (h : PaperScale M D)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop,
      let N := M i ^ k
      let s := gridS k (M i)
      let U := (auxU k (M i):ℝ)
      let R := smoothR (M i)
      ∀ H n b : ℕ, 0 < H → 1 ≤ (n:ℝ) → ((b*n:ℕ):ℝ) ≤ U →
      ∀ C : ℝ, log (H:ℝ) ≤ (n:ℝ) * (C * log R) →
      let d := Fintype.card (sliceData H (b*n) N s)
      log ((H:ℝ) * (N:ℝ)^(b*n)) ≤ ((b*n*s:ℕ):ℝ) * log 2 + log d + U/R ∧
      log d + log H + U/R ≤ (n:ℝ) * ((2*C + 21*b + 1) * log R) := by
  filter_upwards [h.grid_dyadic hk, (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2),
    (tendsto_log_atTop.comp (smooth_top.comp h.m_top)).eventually (eventually_ge_atTop 1),
    (h.U_R k 1 one_pos).def one_pos] with i hg hr hl hu
  intro N s U R H n b hH hn hbn C hcore d
  have hr' : 2 ≤ R := hr
  have hr0 : 0 < R := by linarith
  have hl' : 1 ≤ log R := hl
  have hu' : U ≤ R := by
    simpa only [rpow_one, one_mul, norm_of_nonneg (Nat.cast_nonneg (α := ℝ) (auxU k (M i))),
      norm_of_nonneg (smoothR_pos (M i)).le] using hu
  have hlow : (2:ℝ)^s * R^20 ≤ N := by simpa only [N, Nat.cast_pow] using hg.2
  have hn0 : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hlow
  have hhigh : logb 2 ((N:ℝ)/R^20) ≤ (s:ℝ)+1 := by
    unfold N
    rw [Nat.cast_pow]
    exact (Nat.lt_floor_add_one _).le
  obtain ⟨hq,hcost,hdata⟩ := grid_dimension_loss hr' hlow hhigh
  have hH' : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  have hcard : log (d:ℝ) = log H + ((b*n:ℕ):ℝ)*log ((N/2^s:ℕ):ℝ) := by
    simp only [d, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow]
    rw [log_mul hH'.ne' (pow_pos hq _).ne', log_pow, Nat.cast_mul]
  rw [hcard, log_mul hH'.ne' (pow_pos hn0 _).ne', log_pow]
  constructor
  · rw [Nat.cast_mul (b*n) s]
    have he := div_le_div_of_nonneg_right hbn hr0.le
    rw [div_eq_mul_one_div ((b*n:ℕ):ℝ)] at he
    linarith only [he, mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) (b*n))]
  · have he := mul_le_mul_of_nonneg_left hdata (Nat.cast_nonneg (α := ℝ) (b*n))
    rw [Nat.cast_mul] at he ⊢
    have hb := (div_le_one hr0).mpr hu'
    linarith only [hb, one_le_mul_of_one_le_of_one_le hn hl', hcore, he]

end Q484.TraceNext
