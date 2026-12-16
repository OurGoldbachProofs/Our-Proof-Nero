import Q484.Scales.Paper

namespace Q484.TraceFull
open Filter Asymptotics Q484.Scales Q484.Main

theorem floor_compare {D : ℕ → ℝ} (hd : Tendsto D atTop atTop) :
    ∀ᶠ i in atTop, 1 ≤ (⌊D i⌋₊ : ℝ) ∧ (⌊D i⌋₊ : ℝ) ≤ D i ∧
      D i ≤ 2 * (⌊D i⌋₊ : ℝ) := by
  filter_upwards [hd.eventually (eventually_ge_atTop 2)] with i hi
  have hf := Nat.lt_floor_add_one (D i)
  exact ⟨by linarith, Nat.floor_le (by linarith), by linarith⟩

/-- Taking the integer part preserves both separated logarithmic scales. -/
theorem floor_scale {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ))) :
    PaperScale M (fun i => ⌊D i⌋₊) := by
  refine ⟨hm, tendsto_atTop.mpr ?_, isLittleO_iff.mpr ?_, isLittleO_iff.mpr ?_⟩
  · intro n
    filter_upwards [hd.eventually (eventually_ge_atTop ((n : ℝ) + 1))] with i hi
    change n ≤ ⌊D i⌋₊
    exact_mod_cast (show (n:ℝ) ≤ (⌊D i⌋₊ : ℝ) by linarith [Nat.lt_floor_add_one (D i)])
  · intro ε hε
    filter_upwards [hr.def (half_pos hε), floor_compare hd,
      hd.eventually (eventually_ge_atTop 4)] with i hi h h4
    have hf : 2 ≤ (⌊D i⌋₊ : ℝ) := by linarith [h.2.2]
    have hp : 0 < (⌊D i⌋₊ : ℝ) := by linarith
    have hb := Real.log_le_log (by linarith : 0 < D i) h.2.2
    rw [Real.log_mul (by norm_num) hp.ne'] at hb
    refine hi.trans ?_
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h.1),
      abs_of_nonneg (Real.log_nonneg (h.1.trans h.2.1))]
    calc
      _ ≤ ε / 2 * (2 * Real.log (⌊D i⌋₊ : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_le_log (by norm_num) hf])
          (half_pos hε).le
      _ = _ := by ring
  · intro ε hε
    filter_upwards [hl.def hε, floor_compare hd] with i hi h
    refine le_trans ?_ hi
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h.1),
      abs_of_nonneg (Real.log_nonneg (h.1.trans h.2.1))]
    exact Real.log_le_log (zero_lt_one.trans_le h.1) h.2.1

end Q484.TraceFull
