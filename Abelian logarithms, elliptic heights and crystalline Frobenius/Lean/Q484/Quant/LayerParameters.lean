import Q484.Quant.MovingStage
namespace Q484.Quant
open Filter Topology Q484.Main

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] {d u : ℕ} {E : ℝ} {z : ι → K}

theorem QuantitativeInput.layer_parameters (x : QuantitativeInput d u E z)
    (hd : 0 < d) {a A : ℝ} (ha : 0 < a) (hA : 1 ≤ A) (j : ℕ) (hj : j < u) :
    let c := (1 + x.θ) * ((Fintype.card ι * d : ℕ) : ℝ)
    let y := fun n => x.powerStage A n j
    ∃ β L : ℝ, 0 < β ∧ β < 1 ∧ 0 < L ∧ L*β < a ∧
      (∀ w : ℕ, w ≤ u-j → a*c*w < L) ∧
      Tendsto (fun n => Real.log (stageD β L (y n)) / y n) atTop (𝓝 0) ∧
      Tendsto (fun n => (x.rowBits A 4 n j : ℝ) / Real.log (stageD β L (y n)))
        atTop (𝓝 0) ∧
      (1 ≤ j → Tendsto (fun n => Real.log (coeffHeight (x.f n)) /
        Real.log (stageD β L (y n))) atTop (𝓝 0)) := by
  intro c y
  have hk : 1 ≤ ((Fintype.card ι * d : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card ι * d from Nat.mul_pos Fintype.card_pos hd)
  have hc : 1 ≤ c := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right x.ht.le) hk
  have hw : 1 ≤ ((u-j:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ u-j by omega)
  obtain ⟨β,L,hβ,hgap,hβ',hl,_,hL⟩ := Criterion.quantitative_stage a c x.ε
    ((u-j:ℕ):ℝ) ((u-j:ℕ):ℝ) ha (zero_lt_one.trans_le hc) x.he (zero_lt_one.trans_le hw) le_rfl
  have hb : β < 1 := hβ'.trans_le (one_div_le_one_div_of_le zero_lt_one
    (one_le_mul_of_one_le_of_one_le hc hw) |>.trans (by norm_num))
  have hp : 0 < L := (mul_pos (mul_pos ha (zero_lt_one.trans_le hc))
    (zero_lt_one.trans_le hw)).trans hl
  have hy : Tendsto y atTop atTop := x.powerStage_tendsto (zero_lt_one.trans_le hA) hj
  have hprev (h : 1 ≤ j) := x.previous_height hk hA (x.powerStage A)
    (fun n => by rw [powerStage]) (fun n i hi _ => x.powerStage_step A n i hi) j h hj hβ hp hgap
  refine ⟨β,L,hβ,hb,hp,hL,?_,(log_stageD_sublinear hβ hb L).comp hy,?_,fun h => (hprev h).2⟩
  · intro w h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h)
      (mul_nonneg ha.le (zero_le_one.trans hc))) hl
  have hlog : ∀ᶠ n in atTop, 0 ≤ Real.log (stageD β L (y n)) :=
    (hy.eventually (eventually_ge_atTop 1)).mono fun n hn =>
      Real.log_nonneg (Real.one_le_rpow hn (div_nonneg (Nat.cast_nonneg _) hp.le))
  by_cases hz : j = 0
  · have hlim := (log_y_over_log_stageD hβ hp).comp hy
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [hlog] with n hn
      exact div_nonneg (Nat.cast_nonneg _) hn
    · filter_upwards [hlog,(Real.tendsto_log_atTop.comp hy).eventually
        (eventually_ge_atTop (⌈(4:ℝ)⌉₊:ℝ))] with n hn h
      exact div_le_div_of_nonneg_right (by rw [rowBits,if_pos hz]; exact h) hn
  · have hlim := (hprev (by omega)).1.const_mul 9
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [hlog] with n hn
      exact div_nonneg (Nat.cast_nonneg _) hn
    · filter_upwards [hlog,(x.powerStage_tendsto (zero_lt_one.trans_le hA)
        (show j-1 < u by omega)).eventually (eventually_ge_atTop 1)] with n hn h
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hn
      rw [rowBits,if_neg hz]
      exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ 4*(1+x.powerStage A n (j-1)))).le.trans
        (by linarith)
end Q484.Quant

