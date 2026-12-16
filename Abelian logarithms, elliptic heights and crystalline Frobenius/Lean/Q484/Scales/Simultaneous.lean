import Q484.Scales.Paper

namespace Q484.Scales
open Filter Asymptotics

theorem smooth_log_nat :
    (fun m : ℕ => Real.log (smoothR m)) =o[atTop] (fun m => Real.log (m : ℝ)) := by
  apply smooth_log (m := fun m => m) (D := fun m => m) tendsto_id
  have ht : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht.eventually ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1 / 2 by norm_num)).def
      (Real.sqrt_pos.2 hε))] with m hm hu
  change 0 < Real.log (m:ℝ) at hm
  change ‖Real.log (Real.log (m:ℝ))‖ ≤ Real.sqrt ε * ‖Real.log (m:ℝ) ^ (1 / 2 : ℝ)‖ at hu
  rw [← Real.sqrt_eq_rpow] at hu
  have hs := pow_le_pow_left₀ (norm_nonneg _) hu 2
  simpa only [Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hε.le, Real.sq_sqrt hm.le,
    abs_of_nonneg (sq_nonneg (Real.log (Real.log (m:ℝ)))), abs_of_pos hm] using hs

theorem simultaneous_small {ε : ℝ} (hε : 0 < ε) (A d : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      let L := ⌈smoothR m^31⌉₊^2
      ((A * L^d : ℕ) : ℝ) < (m:ℝ)^ε := by
  have ho := exp_little (F := smoothR) (G := fun m => (m:ℝ))
    (Eventually.of_forall smoothR_pos) tendsto_natCast_atTop_atTop smooth_log_nat
    ((64*d+1 : ℕ) : ℝ) hε
  filter_upwards [ho.def (by norm_num : (0:ℝ) < 1/2),
    smooth_top.eventually (eventually_ge_atTop 2),
    smooth_top.eventually (eventually_ge_atTop (A:ℝ)), eventually_gt_atTop 0]
    with m hu hr hA hm
  intro L
  have hr₀ := smoothR_pos m
  have hr₁ : 1 ≤ smoothR m := by linarith
  have hm₀ : 0 < (m:ℝ)^ε := Real.rpow_pos_of_pos (by positivity) _
  simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos hm₀,
    abs_of_pos (pow_pos hr₀ _)] at hu
  have hc : (⌈smoothR m^31⌉₊ : ℝ) ≤ smoothR m^32 := by
    calc
      _ ≤ smoothR m^31 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ smoothR m^31 * smoothR m := by nlinarith [show 1 ≤ smoothR m^31 from one_le_pow₀ hr₁]
      _ = _ := (pow_succ _ 31).symm
  have hl : (L:ℝ) ≤ smoothR m^64 := by
    unfold L
    rw [Nat.cast_pow, show 64 = 32*2 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hc _
  rw [Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ smoothR m * (smoothR m^64)^d :=
      mul_le_mul hA (pow_le_pow_left₀ (by positivity) hl d) (by positivity) hr₀.le
    _ = smoothR m^(64*d+1) := by rw [pow_succ (smoothR m) (64*d), pow_mul (smoothR m) 64 d, mul_comm]
    _ < _ := by linarith

theorem simultaneous_budget {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1) (c C g : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      let N := m^k
      let q := ⌊(N:ℝ)^ε⌋₊
      let L := ⌈smoothR m^31⌉₊^2
      c ≤ L ∧ L^2 ≤ q ∧ 3 * L.choose (g+1) * C < N^2 ∧ 3 * (L*L) < N ∧ C*q ≤ N^2 := by
  filter_upwards [simultaneous_small hε 1 2, simultaneous_small zero_lt_one (3*C) (g+1),
    simultaneous_small zero_lt_one 3 2, smooth_top.eventually (eventually_ge_atTop (c:ℝ)),
    smooth_top.eventually (eventually_ge_atTop 1), eventually_ge_atTop C,
    eventually_ge_atTop 1] with m hq hg hL hc hr hC hm
  intro N q L
  have hmN : m ≤ N := Nat.le_self_pow hk.ne' _
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hm.trans hmN
  have hqN : q ≤ N := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) ε)).trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN hε'
  refine ⟨?_, Nat.le_floor ?_, ?_, ?_, ?_⟩
  · apply le_trans _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    apply (Nat.cast_le (α := ℝ)).mp
    have hp : smoothR m ≤ smoothR m^31 := by
      simpa only [pow_one] using pow_le_pow_right₀ hr (by decide : 1 ≤ 31)
    exact hc.trans (hp.trans (Nat.le_ceil _))
  · change ((1 * L^2 : ℕ) : ℝ) < (m:ℝ)^ε at hq
    rw [one_mul] at hq
    exact hq.le.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hmN) hε.le)
  · change (((3*C) * L^(g+1) : ℕ) : ℝ) < (m:ℝ)^(1:ℝ) at hg
    rw [Real.rpow_one] at hg
    have h : 3*C * L^(g+1) < m := by exact_mod_cast hg
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)).trans_lt
      (h.trans_le (hmN.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)))
  · change ((3 * L^2 : ℕ) : ℝ) < (m:ℝ)^(1:ℝ) at hL
    rw [Real.rpow_one, sq] at hL
    exact (show 3 * (L*L) < m by exact_mod_cast hL).trans_le hmN
  · rw [sq]
    exact Nat.mul_le_mul (hC.trans hmN) hqN

end Q484.Scales


