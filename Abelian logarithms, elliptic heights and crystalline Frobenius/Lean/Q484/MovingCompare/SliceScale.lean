import Q484.Scales.Dyadic
import Q484.Smooth.SliceDimension

namespace Q484.MovingCompare
open Q484.Scales Q484.Smooth Filter Real

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem slice_log_card {H b L k N s d₀ : ℕ} {R : ℝ}
    (hs : s = ⌊Real.logb 2 ((N:ℝ)/R^20)⌋₊) (hr : 1 ≤ Real.log R)
    (hn : 0 < N) (hh : 0 < H) (hq : 0 < N / 2^s)
    (e : Fin d₀ ≃ sliceData H (b*L^k) N s) :
    log d₀ ≤ log H + (b:ℝ)*L^k*21*log R := by
  have hc : d₀ = H * (N / 2^s)^(b*L^k) := by
    simpa only [sliceData, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      using Fintype.card_congr e
  have hp : 0 < ((N / 2^s : ℕ) : ℝ) := by exact_mod_cast hq
  have hR : R ≠ 0 := by
    intro hz
    rw [hz, Real.log_zero] at hr
    norm_num at hr
  have ht : Real.logb 2 ((N:ℝ)/R^20) < (s:ℝ)+1 := by
    rw [hs]
    exact Nat.lt_floor_add_one _
  rw [Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num)),
    Real.log_div (by positivity) (pow_ne_zero _ hR), Real.log_pow] at ht
  have hm : ((N / 2^s : ℕ) : ℝ) * (2:ℝ)^s ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N (2^s)
  have hl := Real.log_le_log (by positivity) hm
  rw [Real.log_mul hp.ne' (by positivity), Real.log_pow] at hl
  have hu : log ((N / 2^s : ℕ) : ℝ) ≤ 21 * log R := by
    push_cast at ht
    linarith only [hr, ht, hl, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [hc, Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Nat.cast_mul, Nat.cast_pow]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ (b:ℝ)*L^k*(21*log R) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring

theorem slice_grid_lower {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ}
    (hk : 0 < k) (b : ℕ) :
    ∀ᶠ i in atTop, let s := gridS k (m i); let L := ⌈X (m i)^3⌉₊
      let U := auxU k (m i); let N := (m i)^k
      2^s*(b*L^k)*2*U^300 ≤ 2^s*(N/2^s) := by
  filter_upwards [h.grid_dyadic hk, h.m_top.eventually (eventually_ge_atTop 2),
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop (b*2)),
    (h.U_R k ((1+k+300:ℕ):ℝ) (show 0 < ((20:ℕ):ℝ) by norm_num)).def zero_lt_one]
    with i hd hm hb hu
  intro s L U N
  have hx : 1 ≤ X (m i) := by
    rw [X, Real.logb, le_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have hl : L ≤ U := Nat.ceil_mono (pow_le_pow_right₀ hx (by omega : 3 ≤ 10*k))
  have hprod : b*L^k*2*U^300 ≤ U^(1+k+300) := by
    rw [pow_add, pow_add, pow_one]
    calc
      _ = b*2*L^k*U^300 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hb (Nat.pow_le_pow_left hl _))
  have hp := smoothR_pos (m i)
  change ‖(U:ℝ)^((1+k+300:ℕ):ℝ)‖ ≤ 1 * ‖smoothR (m i)^((20:ℕ):ℝ)‖ at hu
  simp only [Real.rpow_natCast, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (pow_nonneg hp.le 20),
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) U) _)] at hu
  have hbound : 2^s * U^(1+k+300) ≤ N := by
    have he := (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (2:ℝ)^s)).trans hd.2
    exact_mod_cast he
  rw [mul_assoc (2^s) (b*L^k) 2, mul_assoc (2^s)]
  apply Nat.mul_le_mul_left
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^s)).mpr
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ hprod).trans hbound

end Q484.MovingCompare
