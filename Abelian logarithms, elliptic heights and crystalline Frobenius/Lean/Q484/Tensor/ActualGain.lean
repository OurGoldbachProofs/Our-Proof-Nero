import Q484.Criterion.GridBudget
import Q484.Criterion.TowerGain
import Q484.Readout.DiscCover

namespace Q484.Tensor
open Filter Asymptotics NumberField Q484.Readout

variable {ι : Type*} {l : Filter ι}

theorem actual_gain_power (m D R : ι → ℝ) (C a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hR : Tendsto R l atTop)
    (hp : ∀ᶠ i in l, 0 ≤ m i ∧ 1 ≤ D i)
    (hr : (fun i => Real.log (R i)) =o[l] (fun i => Real.log (D i))) :
    ∀ᶠ i in l, m i * R i ^ C * (R i)^3 ≤ c * (m i * D i ^ a) := by
  filter_upwards [hp, tendsto_atTop.1 hR 1, tendsto_atTop.1 hR (1 / c),
    (hr.const_mul_left (C + 4)).bound ha] with i hi h1 h2 h3
  have hpos := zero_lt_one.trans_le h1
  have hd := zero_lt_one.trans_le hi.2
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hi.2)] at h3
  have hpow : R i ^ (C + 4) ≤ D i ^ a := by
    rw [Real.rpow_def_of_pos hpos, Real.rpow_def_of_pos hd]
    apply Real.exp_le_exp.mpr
    linarith [(le_abs_self _).trans h3]
  rw [Real.rpow_add hpos, show R i ^ (4 : ℝ) = R i ^ (4 : ℕ) by norm_num] at hpow
  have hm := hi.1
  have hx := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp h2)
    (show 0 ≤ m i * R i ^ C * (R i)^3 by positivity)
  linarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hc.le hm)]

theorem actual_gain (m D R bits : ι → ℝ) (q t n r : ι → ℕ)
    (F : ι → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (G : ∀ i, Ideal (𝓞 (F i))) (C a weight floorLoss : ℝ)
    (ha : 0 < a) (hw : 0 < weight)
    (hR : Tendsto R l atTop)
    (hr : (fun i => Real.log (R i)) =o[l] (fun i => Real.log (D i)))
    (hq : (fun i => (q i : ℝ)) =o[l] (fun i => m i * D i ^ a))
    (hp : ∀ᶠ i in l, 1 ≤ m i ∧ 1 ≤ D i ∧ 0 ≤ bits i ∧ bits i ≤ m i * R i ^ C ∧
      (r i : ℝ) + 2 ≤ R i ∧ (n i : ℝ) + 1 ≤ R i ∧ (t i : ℝ) ≤ R i)
    (hc : ∀ᶠ i in l,
      Real.logb 2 (Module.finrank ℚ (F i) : ℝ) ≤ m i * R i ^ C ∧
      Real.logb 2 |(NumberField.discr (F i) : ℝ)| / (Module.finrank ℚ (F i) : ℝ)
        ≤ m i * R i ^ C ∧
      Real.logb 2 (FractionalIdeal.absNorm
        (G i : FractionalIdeal (nonZeroDivisors (𝓞 (F i))) (F i)) : ℝ) /
          (Module.finrank ℚ (F i) : ℝ) ≤ m i * R i ^ C)
    (hC : 0 ≤ C) :
    ∀ᶠ i in l,
      Real.logb 2 (Module.finrank ℚ (F i) : ℝ) +
      Real.logb 2 |(NumberField.discr (F i) : ℝ)| / (Module.finrank ℚ (F i) : ℝ) +
      2 * q i + t i * (discCost
        (G i : FractionalIdeal (nonZeroDivisors (𝓞 (F i))) (F i)) + Real.logb 2 3) ≤
      weight * (m i * D i ^ a - floorLoss) ∧
      bits i * ((r i : ℝ) + 2) * ((n i : ℝ) + (n i + 1 : ℝ) * t i + 1) ≤
        29 * (m i * D i ^ a) := by
  have hpos := hp.mono fun i h => And.intro (zero_le_one.trans h.1) h.2.1
  filter_upwards [hp, hc, tendsto_atTop.1 hR 1, tendsto_atTop.1 hR (Real.logb 2 3),
    tendsto_atTop.1 hR (weight * floorLoss),
    actual_gain_power m D R C a (weight / 16) ha (by positivity) hR hpos hr,
    actual_gain_power m D R C a 1 ha zero_lt_one hR hpos hr,
    hq.bound (show 0 < weight / 8 by positivity)] with i hi hcost h1 h3 hf hs hb hqi
  obtain ⟨hm, hd, hb0, hb1, hri, hn, ht⟩ := hi
  obtain ⟨hdeg, hdisc, hden⟩ := hcost
  have he := one_le_mul_of_one_le_of_one_le hm (Real.one_le_rpow h1 hC)
  have he0 := zero_le_one.trans he
  have h0 := zero_le_one.trans h1
  have h2 : R i ≤ (R i)^2 := by nlinarith
  have h23 : (R i)^2 ≤ (R i)^3 := by nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (R i))]
  have hbig := mul_le_mul_of_nonneg_left (h2.trans h23) he0
  have hbig' := mul_le_mul_of_nonneg_left h23 he0
  have hsq := le_mul_of_one_le_left (sq_nonneg (R i)) he
  have hl := le_mul_of_one_le_left h0 he
  have hsmall := le_mul_of_one_le_right he0 h1
  have hprec := zero_le_one.trans (one_le_mul_of_one_le_of_one_le hm (Real.one_le_rpow hd ha.le))
  simp only [Real.norm_eq_abs, abs_of_nonneg hprec, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (q i))] at hqi
  constructor
  · unfold discCost
    rw [add_div]
    have hsum := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hdeg (add_le_add hdisc hden)) h3) (Nat.cast_nonneg (α := ℝ) (t i))
    have hprod := mul_le_mul_of_nonneg_right ht (show 0 ≤ m i * R i ^ C +
      (m i * R i ^ C + m i * R i ^ C) + R i by positivity)
    linarith
  · have hlen := mul_le_mul hn ht (Nat.cast_nonneg _) h0
    have hlen' : (n i : ℝ) + (n i + 1 : ℝ) * t i + 1 ≤ 2 * R i ^ 2 := by linarith
    have hx := mul_le_mul hb1 hri (by positivity) he0
    have hy := mul_le_mul hx hlen' (by positivity) (mul_nonneg he0 h0)
    linarith

theorem actual_gain_ceil (m D : ι → ℝ) (a b : ℝ) (hb : 0 ≤ b) (hab : b < a)
    (hm : ∀ᶠ i in l, 1 ≤ m i) (hd : Tendsto D l atTop) :
    (fun i => (⌈m i * D i ^ b⌉₊ : ℝ)) =o[l] (fun i => m i * D i ^ a) := by
  refine isLittleO_iff.2 fun c hc => ?_
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp hd
  filter_upwards [hm, tendsto_atTop.1 hd 1, tendsto_atTop.1 ht (2 / c)] with i hi hD hh
  have hpos := zero_lt_one.trans_le hD
  have hm' := zero_lt_one.trans_le hi
  have h1 := one_le_mul_of_one_le_of_one_le hi (Real.one_le_rpow hD hb)
  have h2 := Nat.ceil_lt_add_one (zero_le_one.trans h1)
  change 2 / c ≤ D i ^ (a - b) at hh
  have hx := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp hh) (zero_le_one.trans h1)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ m i * D i ^ a)]
  have he : D i ^ a = D i ^ b * D i ^ (a - b) := by
    rw [← Real.rpow_add hpos, show b + (a - b) = a by ring]
  rw [he]
  linarith

theorem actual_gain_grid {V W : Type} [Fintype V] [DecidableEq V]
    (s : Finset W) (U n r b m c : ℕ)
    (hd : U^100 * ((n+1) * ((r+1)*b)) + 1 ≤ m^c)
    (hc : m ^ (c * Fintype.card V) ≤ 2^U) :
    Fintype.card (V → Fin (U^100 * ((n+1) * ((r+1)*b)) + 1)) ≤ 2^U :=
  (Q484.Criterion.grid_error_budget (V := V) s (U^100) n ((r+1)*b) m c U
    hd hc (fun _ _ => 0) 0 le_rfl (fun _ _ _ => le_rfl)).1

end Q484.Tensor
