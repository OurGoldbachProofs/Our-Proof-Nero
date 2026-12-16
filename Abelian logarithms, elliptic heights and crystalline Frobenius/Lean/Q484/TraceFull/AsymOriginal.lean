import Q484.Quant.DivisionCost
import Q484.Scales.UpperEnvelope
import Q484.Scales.UpperSufficient

namespace Q484.TraceFull
open Q484.Quant Q484.Scales NumberField Module Filter

set_option maxHeartbeats 1800000 in
/-- Sections 2 and 3.5. Uniform in the number field and in the chosen
set of finite places. The loss from taking the floor is at most q. -/
theorem asymOriginal {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (p e : ℕ) (C : ℝ) :
    ∀ᶠ i in atTop, ∀ (F : Type) [Field F] [NumberField F] (H w : ℝ),
      (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ (m i : ℝ)^e →
      H ≤ (m i : ℝ) * smoothR (m i)^C → (D i : ℝ)^(-a) ≤ w →
      Real.logb 2 p ≤ precision a (m i) (D i) / 3 ∧
      (upperQ a (m i) (D i) : ℝ) ≤ 2 * precision a (m i) (D i) / 3 ∧
      Real.logb 2 (finrank ℚ F : ℝ) +
        Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
        2 * upperQ a (m i) (D i) + ((auxU k (m i)^100 : ℕ) : ℝ) * H ≤
        w * (precision a (m i) (D i) / 3 - Real.logb 2 p) := by
  let c : ℝ := ((2 * (1 * e + 1) : ℕ) : ℝ)
  have hp : 0 < a / 2 := by positivity
  filter_upwards [h.upper_envelope hk ha C, h.m_top.eventually (eventually_gt_atTop 0),
    h.D_top.eventually (eventually_gt_atTop 0), h.threshold hp 32,
    h.threshold hp (Real.logb 2 p), h.threshold hp (c / Real.log 2)]
    with i env hm hd h32 hlog hc
  intro F _ _ H w hF hH hw
  obtain ⟨_, h12, _, _, _, hcost⟩ := env
  have hm1 : 1 ≤ (m i : ℝ) := by exact_mod_cast hm
  have hd1 : 1 ≤ (D i : ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (D i : ℝ) := zero_lt_one.trans_le hd1
  let q := (upperQ a (m i) (D i) : ℝ)
  have hq : (m i : ℝ) * (D i : ℝ)^(a/2) ≤ q := (upperQ_bounds hm hd h12).1
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have hqP : 3 * q ≤ precision a (m i) (D i) := upperQ_precision hm hd ha h12
  have hpq : Real.logb 2 p ≤ q :=
    (hlog.trans (le_mul_of_one_le_left (by positivity) hm1)).trans hq
  have hp0 : Real.logb 2 p ≤ precision a (m i) (D i) / 3 := by linarith only [hpq,hqP]
  refine ⟨hp0, ?_, ?_⟩
  · change q ≤ _
    linarith only [hqP,hq0]
  have hf := division_binary_cost F (k := 1) (e := e) hm hm1
    (by simpa only [pow_one,one_mul] using hF)
  have hfq : c * Real.logb 2 (m i : ℝ) ≤ q := by
    rw [Real.logb]
    calc
      _ ≤ c * ((m i : ℝ) / Real.log 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          ((Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm1)).trans
            (sub_le_self _ zero_le_one)) (Real.log_nonneg (by norm_num))) (by unfold c; positivity)
      _ = (m i : ℝ) * (c / Real.log 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans hq
  have hfield := hf.trans hfq
  have ht : ((auxU k (m i)^100 : ℕ) : ℝ) * H ≤ q := by
    rw [Nat.cast_pow]
    have hn := mul_le_mul_of_nonneg_left hH
      (by positivity : 0 ≤ (auxU k (m i) : ℝ)^100)
    have hW : 0 ≤ (m i : ℝ) * smoothR (m i)^C :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (smoothR_pos _).le _)
    linarith only [hn,hcost,hW,pow_nonneg (Nat.cast_nonneg (α := ℝ) (auxU k (m i))) 350,hq0]
  have hbig : 15 * q ≤ (m i : ℝ) * (D i : ℝ)^a := by
    have hceil : q < (m i : ℝ) * (D i : ℝ)^(a/2) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hmul := mul_le_mul_of_nonneg_left h32
      (by positivity : 0 ≤ (m i : ℝ) * (D i : ℝ)^(a/2))
    rw [mul_assoc _ _ ((D i : ℝ)^(a/2)), ← Real.rpow_add hd0, show a/2+a/2 = a by ring] at hmul
    have hbase := le_mul_of_one_le_left (by positivity : 0 ≤ (D i : ℝ)^(a/2)) hm1
    linarith only [hceil,hmul,hbase,h32]
  have hw1 : (D i : ℝ)^(-a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hd1 (neg_nonpos.mpr ha.le)
  have hloss := (mul_le_mul_of_nonneg_left hpq
    (by positivity : 0 ≤ (D i : ℝ)^(-a))).trans (mul_le_of_le_one_left hq0 hw1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hp0))
  rw [mul_sub]
  have hmain := threshold_precision hd (m i) a
  change _ + 2 * q + _ ≤ _
  linarith only [hmain,hbig,hfield,ht,hloss]

set_option maxHeartbeats 1800000 in
/-- Sections 2 and 3.5 with only half the original weight in the chosen
set of finite places. The loss from taking the floor is at most q. -/
theorem asymOriginalHalf {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (p e : ℕ) (C : ℝ) :
    ∀ᶠ i in atTop, ∀ (F : Type) [Field F] [NumberField F] (H w : ℝ),
      (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ (m i : ℝ)^e →
      H ≤ (m i : ℝ) * smoothR (m i)^C → (D i : ℝ)^(-a) / 2 ≤ w →
      Real.logb 2 p ≤ precision a (m i) (D i) / 3 ∧
      (upperQ a (m i) (D i) : ℝ) ≤ 2 * precision a (m i) (D i) / 3 ∧
      Real.logb 2 (finrank ℚ F : ℝ) +
        Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
        2 * upperQ a (m i) (D i) + ((auxU k (m i)^100 : ℕ) : ℝ) * H ≤
        w * (precision a (m i) (D i) / 3 - Real.logb 2 p) := by
  let c : ℝ := ((2 * (1 * e + 1) : ℕ) : ℝ)
  have hp : 0 < a / 2 := by positivity
  filter_upwards [h.upper_envelope hk ha C, h.m_top.eventually (eventually_gt_atTop 0),
    h.D_top.eventually (eventually_gt_atTop 0), h.threshold hp 64,
    h.threshold hp (Real.logb 2 p), h.threshold hp (c / Real.log 2)]
    with i env hm hd h64 hlog hc
  intro F _ _ H w hF hH hw
  obtain ⟨_, h12, _, _, _, hcost⟩ := env
  have hm1 : 1 ≤ (m i : ℝ) := by exact_mod_cast hm
  have hd1 : 1 ≤ (D i : ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (D i : ℝ) := zero_lt_one.trans_le hd1
  let q := (upperQ a (m i) (D i) : ℝ)
  have hq : (m i : ℝ) * (D i : ℝ)^(a/2) ≤ q := (upperQ_bounds hm hd h12).1
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have hqP : 3 * q ≤ precision a (m i) (D i) := upperQ_precision hm hd ha h12
  have hpq : Real.logb 2 p ≤ q :=
    (hlog.trans (le_mul_of_one_le_left (by positivity) hm1)).trans hq
  have hp0 : Real.logb 2 p ≤ precision a (m i) (D i) / 3 := by linarith only [hpq,hqP]
  refine ⟨hp0, ?_, ?_⟩
  · change q ≤ _
    linarith only [hqP,hq0]
  have hf := division_binary_cost F (k := 1) (e := e) hm hm1
    (by simpa only [pow_one,one_mul] using hF)
  have hfq : c * Real.logb 2 (m i : ℝ) ≤ q := by
    rw [Real.logb]
    calc
      _ ≤ c * ((m i : ℝ) / Real.log 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          ((Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm1)).trans
            (sub_le_self _ zero_le_one)) (Real.log_nonneg (by norm_num))) (by unfold c; positivity)
      _ = (m i : ℝ) * (c / Real.log 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans hq
  have hfield := hf.trans hfq
  have ht : ((auxU k (m i)^100 : ℕ) : ℝ) * H ≤ q := by
    rw [Nat.cast_pow]
    have hn := mul_le_mul_of_nonneg_left hH
      (by positivity : 0 ≤ (auxU k (m i) : ℝ)^100)
    have hW : 0 ≤ (m i : ℝ) * smoothR (m i)^C :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (smoothR_pos _).le _)
    linarith only [hn,hcost,hW,pow_nonneg (Nat.cast_nonneg (α := ℝ) (auxU k (m i))) 350,hq0]
  have hbig : 30 * q ≤ (m i : ℝ) * (D i : ℝ)^a := by
    have hceil : q < (m i : ℝ) * (D i : ℝ)^(a/2) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hmul := mul_le_mul_of_nonneg_left h64
      (by positivity : 0 ≤ (m i : ℝ) * (D i : ℝ)^(a/2))
    rw [mul_assoc _ _ ((D i : ℝ)^(a/2)), ← Real.rpow_add hd0, show a/2+a/2 = a by ring] at hmul
    have hbase := le_mul_of_one_le_left (by positivity : 0 ≤ (D i : ℝ)^(a/2)) hm1
    linarith only [hceil,hmul,hbase,h64]
  have hw1 : (D i : ℝ)^(-a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hd1 (neg_nonpos.mpr ha.le)
  have hloss := (mul_le_mul_of_nonneg_left hpq
    (by positivity : 0 ≤ (D i : ℝ)^(-a))).trans (mul_le_of_le_one_left hq0 hw1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hp0))
  rw [div_mul_eq_mul_div, mul_sub]
  have hmain := threshold_precision hd (m i) a
  change _ + 2 * q + _ ≤ _
  linarith only [hmain,hbig,hfield,ht,hloss,hq0]

end Q484.TraceFull
