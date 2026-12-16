import Q484.Scales.Paper

namespace Q484.Scales
open Filter

theorem PaperScale.box_base {m D : ℕ → ℕ} (h : PaperScale m D)
    (L : Type) [Field L] [NumberField L] {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ i in atTop, smoothR (m i)^(-γ) * (Module.finrank ℚ L:ℝ) < 2 := by
  filter_upwards [((tendsto_rpow_atTop hγ).comp (smooth_top.comp h.m_top)).eventually
    (eventually_gt_atTop (Module.finrank ℚ L:ℝ))] with i hi
  have hr := smoothR_pos (m i)
  have hi' : (Module.finrank ℚ L:ℝ) < smoothR (m i)^γ := hi
  rw [Real.rpow_neg hr.le, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos hr _)]
  linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ L)]

private theorem box_large {m D : ℕ → ℕ} (h : PaperScale m D) (a c : ℝ) :
    ∀ᶠ i in atTop, 1 ≤ precision a (m i) (D i) * smoothR (m i)^c := by
  filter_upwards [h.m_top.eventually (eventually_gt_atTop 1),
    h.D_top.eventually (eventually_gt_atTop 0),
    (h.precision_ratio a c).eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with i hm hd hr
  have hp : 0 < precision a (m i) (D i) * smoothR (m i)^c := by
    have := smoothR_pos (m i)
    unfold precision
    positivity
  have hl := Real.log_pos (show (1:ℝ) < m i by exact_mod_cast hm)
  have hh := (lt_div_iff₀ hl).mp hr
  linarith [Real.log_le_sub_one_of_pos hp]

set_option maxHeartbeats 800000 in
theorem PaperScale.box_word {m D : ℕ → ℕ} (h : PaperScale m D)
    (L : Type) [Field L] [NumberField L] {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (z₀ η E : ℝ) (hE : max (3*(10*z₀)+1) (2*(10*z₀+1)+1)+1 ≤ E) :
    ∀ᶠ i in atTop,
      let P := precision a (m i) (D i)
      let R := smoothR (m i)
      let tol := (2:ℝ)^(-3*P*R^(η+1))
      let δ := tol+tol
      let b₁ := (2:ℝ)^(P*R^(2*(10*z₀+1)+1))
      let B₁ := (2:ℝ)^(P*R^(3*(10*z₀)+1))
      let W := b₁+δ
      let bound := (2:ℝ)^((m i:ℝ)^(10:ℝ))
      R^(-γ) * (Module.finrank ℚ L:ℝ) < 2 ∧
      0 ≤ B₁ ∧ 0 ≤ bound ∧ 1 ≤ W ∧ 0 ≤ δ ∧ b₁+δ ≤ W ∧
      W ≤ (2:ℝ)^(P*R^E) ∧ B₁ ≤ (2:ℝ)^(P*R^E) ∧
      δ ≤ (2:ℝ)^(-3*(P*R^η)) ∧ bound ≤ (2:ℝ)^((m i:ℝ)^10) := by
  filter_upwards [h.box_base L hγ, box_large h a η,
    box_large h a (2*(10*z₀+1)+1), (smooth_top.comp h.m_top).eventually
      (eventually_ge_atTop 2)] with i hbase heta hsmall hr
  intro P R tol δ b₁ B₁ W bound
  have hr₂ : 2 ≤ R := hr
  have hr₁ : 1 ≤ R := by linarith
  have hr₀ : 0 < R := by linarith
  have hp : 0 ≤ P := by unfold P precision; positivity
  have h₂ : (0:ℝ) < 2 := by norm_num
  have mono : ∀ {u v : ℝ}, u ≤ v → (2:ℝ)^u ≤ 2^v :=
    fun huv => Real.rpow_le_rpow_of_exponent_le (by norm_num) huv
  change 1 ≤ P*R^η at heta
  change 1 ≤ P*R^(2*(10*z₀+1)+1) at hsmall
  have hδ : δ ≤ (2:ℝ)^(-3*(P*R^η)) := by
    unfold δ tol
    rw [← two_mul, mul_comm, ← Real.rpow_add_one h₂.ne']
    apply mono
    rw [Real.rpow_add_one hr₀.ne']
    linarith only [heta, mul_le_mul_of_nonneg_left hr₂ (zero_le_one.trans heta)]
  have hδ₀ : 0 ≤ δ := by unfold δ tol; positivity
  have hδ₁ : δ ≤ 1 := hδ.trans (Real.rpow_le_one_of_one_le_of_nonpos
    (by norm_num) (by linarith))
  have hb₁ : 1 ≤ b₁ := Real.one_le_rpow (by norm_num) (zero_le_one.trans hsmall)
  have hlarge : 2*(10*z₀+1)+1+1 ≤ E :=
    by linarith [le_max_right (3*(10*z₀)+1) (2*(10*z₀+1)+1)]
  have hbig : 3*(10*z₀)+1 ≤ E := by linarith [le_max_left (3*(10*z₀)+1) (2*(10*z₀+1)+1)]
  refine ⟨hbase, by unfold B₁; positivity, by unfold bound; positivity,
    hb₁.trans (le_add_of_nonneg_right hδ₀), hδ₀, le_rfl, ?_, ?_, hδ, ?_⟩
  · refine (add_le_add le_rfl (hδ₁.trans hb₁)).trans ?_
    unfold b₁
    rw [← two_mul, mul_comm, ← Real.rpow_add_one h₂.ne']
    apply mono
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr₁ hlarge) hp)
    conv_rhs => rw [Real.rpow_add_one hr₀.ne']
    linarith only [hsmall, mul_le_mul_of_nonneg_left hr₂ (zero_le_one.trans hsmall)]
  · exact mono (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁ hbig) hp)
  · unfold bound
    rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, Real.rpow_natCast]

end Q484.Scales


