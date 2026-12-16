import Q484.ReceivingFull.HeightScale

namespace Q484.ReceivingFull
open Q484.Local Q484.PositiveSection Q484.Readout Q484.Scales Real Filter
open scoped Topology

variable {seq deg : ℕ → ℕ}

private theorem height_input (scale : PaperScale seq deg) (a z : ℝ) (hz : 1 ≤ z) :
    ∀ᶠ i in atTop,
      let R := smoothR (seq i)
      let P := precision a (seq i) (deg i)
      1 ≤ P * R^z ∧ log (P * R^z) ≤ 2 * R^z := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 2),
    scale.D_top.eventually (eventually_gt_atTop 0),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    (scale.U_R 1 1 (by norm_num : (0 : ℝ) < 1)).def (by norm_num : (0 : ℝ) < 1),
    (scale.precision_ratio a z).eventually (Ioo_mem_nhds
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))] with i hm hd hr hu hp
  intro R P
  have hm' : (1 : ℝ) < seq i := by exact_mod_cast (show 1 < seq i by omega)
  have hd' : (0 : ℝ) < deg i := by exact_mod_cast hd
  have hm0 := zero_lt_one.trans hm'
  have hr0 : 0 < R := smoothR_pos _
  have hprod : 0 < P * R^z := by unfold P precision; positivity
  have hx : 1 ≤ X (seq i) := by
    rw [X, Real.logb, le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)), one_mul]
    exact log_le_log (by norm_num) (by exact_mod_cast hm)
  have hmx : log (seq i : ℝ) ≤ X (seq i) := by
    rw [X,Real.logb,le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))]
    exact mul_le_of_le_one_right (log_pos hm').le
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hxu : X (seq i) ≤ (auxU 1 (seq i) : ℝ) := by
    have hpow : X (seq i) ≤ X (seq i) ^ (10*1 : ℕ) := by
      simpa using pow_le_pow_right₀ hx (by norm_num : 1 ≤ 10*1)
    exact hpow.trans (Nat.le_ceil _)
  simp only [Real.rpow_one, one_mul, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (auxU 1 (seq i))), abs_of_pos (smoothR_pos _)] at hu
  have hrz : R ≤ R^z := by
    simpa using (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ R from hr) hz)
  have he : log (seq i : ℝ) ≤ R^z := hmx.trans (hxu.trans (hu.trans hrz))
  have hlog : 0 < log (P * R^z) := by
    have ht := (lt_div_iff₀ (log_pos hm')).mp hp.1
    simpa only [zero_mul] using ht
  refine ⟨?_, ((div_lt_iff₀ (log_pos hm')).mp hp.2).le.trans (mul_le_mul_of_nonneg_left he (by norm_num))⟩
  rw [← exp_log hprod]
  exact one_le_exp hlog.le

set_option maxHeartbeats 1200000 in
/-- The constants attached to the fixed chart only affect the starting
index. The cutoff, order, polynomial degree and coefficient height can
be chosen after the index. -/
theorem height_scale (scale : PaperScale seq deg) (J : Type) [Fintype J]
    (n l b₀ : ℕ) (Hw a z : ℝ) (hz : 1 ≤ z) :
    ∀ᶠ i in atTop,
    let R := smoothR (seq i)
    let P := precision a (seq i) (deg i)
    ∀ (cut order d₀ : ℕ) (Hq : ℝ), (cut : ℝ) ≤ P*R^z → (order : ℝ) ≤ P*R^z →
      (d₀ : ℝ) ≤ P*R^z → Hq ≤ P*R^z →
    let d := cut + order + (d₀ + (cut + order)*b₀)
    let H₁ := zeroDiscHeight J n l cut order
      (zeroWordHeight (Unit ⊕ (Option (Fin n) × J)) l (cut+order) d₀ b₀ Hq Hw)
    let degree := 2*(cut+order)+cut
    let H := H₁ + log (((degree+1)^Fintype.card (Fin n ⊕ (Fin n × Fin n)) : ℕ) : ℝ)
    let logSize := log (((d : ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin n) × J)))
    H ≤ P*R^(3*z+1) ∧ (d : ℝ) ≤ P*R^(3*z+1) ∧ logSize ≤ P*R^(3*z+1) := by
  let I := Unit ⊕ (Option (Fin n) × J)
  let Y := Fin n ⊕ (Fin n × Fin n)
  have ht : Tendsto (fun i => smoothR (seq i)) atTop atTop := smooth_top.comp scale.m_top
  have hb (u : ℝ) : ∀ᶠ i in atTop, u ≤ smoothR (seq i)^z := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1),
      ht.eventually (eventually_ge_atTop u)] with i hr hu
    exact hu.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hr hz)
  filter_upwards [height_input scale a z hz, ht.eventually (eventually_ge_atTop 100), hb 1,
    hb n, hb l, hb b₀, hb Hw, hb (Fintype.card I), hb (Fintype.card Y),
    hb (log (2*(n : ℝ)+3)),
    hb (log (((Fintype.card I : ℝ)+1)*((b₀ : ℝ)+1)^Fintype.card I))]
    with i hX hr hb1 hn hl h₀ hw hi hj hr' hf
  intro R P cut order d₀ Hq hc ho hd hq d H₁ degree H logSize
  let X := P * R^z
  let B := R^z
  have hx : 1 ≤ X := hX.1
  have hb' : 1 ≤ B := hb1
  have hx0 : 0 ≤ X := by linarith only [hx]
  have hb0 : 0 ≤ B := by linarith only [hb']
  have hxb : X ≤ X * B := le_mul_of_one_le_right hx0 hb'
  have hk : ((cut+order : ℕ) : ℝ) ≤ 2*X := by
    rw [Nat.cast_add]
    change (cut : ℝ) ≤ X at hc
    change (order : ℝ) ≤ X at ho
    linarith only [hc,ho]
  have hword := height_word I l (cut+order) d₀ b₀ Hq Hw X B hx hb' hX.2 hk hd hq hw hi h₀ hl hf
  have hdisc : H ≤ 50*X*B := height_disc J n l cut order _ X B hx hb' hc ho hn hl hi hj hr' hword
  have hd' : (d : ℝ) ≤ 5*X*B := by
    unfold d
    rw [Nat.cast_add, Nat.cast_add d₀, Nat.cast_mul]
    have hmul : ((cut+order : ℕ) : ℝ) * b₀ ≤ 2*X*B :=
      mul_le_mul hk h₀ (Nat.cast_nonneg _) (by positivity)
    change (d₀ : ℝ) ≤ X at hd
    linarith only [hk,hd,hmul,hxb]
  have hsize : logSize ≤ B*(5*X*B) :=
    (height_power d (Fintype.card I)).trans (mul_le_mul hi hd' (Nat.cast_nonneg _) hb0)
  have hr0 : 0 < R := smoothR_pos _
  have hr1 : 100 ≤ R := hr
  have hfinal : 50 * X * B * B ≤ P*R^(3*z+1) := by
    calc
      _ ≤ X * B * B * R := by
        have ht' := mul_le_mul_of_nonneg_left (show 50 ≤ R by linarith only [hr1])
          (show 0 ≤ X * B * B by positivity)
        linarith only [ht']
      _ = _ := by
        unfold X B
        rw [show 3*z+1 = z+z+z+1 by ring, Real.rpow_add hr0, Real.rpow_add hr0,
          Real.rpow_add hr0, Real.rpow_one]
        ring
  have hb2 := le_mul_of_one_le_right (show 0 ≤ 50 * X * B by positivity) hb'
  exact ⟨hdisc.trans (hb2.trans hfinal),
    hd'.trans ((by linarith only [show 0 ≤ X * B by positivity] : 5*X*B ≤ 50*X*B).trans
      (hb2.trans hfinal)),
    hsize.trans ((by linarith only [show 0 ≤ X * B * B by positivity] :
      B*(5*X*B) ≤ 50*X*B*B).trans hfinal)⟩

end Q484.ReceivingFull

