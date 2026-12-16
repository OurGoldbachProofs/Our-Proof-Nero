import Q484.Scales.Absorption

namespace Q484.Scales
open Filter Asymptotics

theorem PaperScale.word_scale {m D : ℕ → ℕ} (h : PaperScale m D) (k d : ℕ)
    {a C E β η : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hE : C ≤ E)
    (hb : C < β-1) (he : E < η) (hb' : β-1 ≤ η) :
    ∀ᶠ i in atTop,
      let P := precision a (m i) (D i)
      let R := smoothR (m i)
      let U := auxU k (m i)
      let x := P*R^C
      let y := P*R^E
      let z := P*R^η
      10 ≤ m i ∧ 4 ≤ x ∧ x ≤ (m i:ℝ)^2 ∧ x ≤ y ∧ z ≤ (m i:ℝ)^4 ∧
      4*y*((d+1:ℕ):ℝ) ≤ z ∧ P*R^(β-1) ≤ z ∧
      40*x*(U:ℝ)*((U^100+1:ℕ):ℝ) ≤ P*R^(β-1) := by
  have ht := smooth_top.comp h.m_top
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 10),
    h.D_top.eventually (eventually_ge_atTop 1), ht.eventually (eventually_ge_atTop 1),
    h.precision_square a C, h.precision_square a η,
    ((tendsto_rpow_atTop (sub_pos.mpr he)).comp ht).eventually
      (eventually_ge_atTop (4*((d+1:ℕ):ℝ))),
    h.m_top.eventually (U_pos k),
    (h.U_R k 101 (sub_pos.mpr hb)).def (show (0:ℝ) < 1/80 by norm_num)]
    with i hm hd hr hsq hz hdR hu huR
  try dsimp only
  have hm' : (10:ℝ) ≤ m i := by exact_mod_cast hm
  have hd' : (1:ℝ) ≤ D i := by exact_mod_cast hd
  have hr' : 1 ≤ smoothR (m i) := hr
  have hr₀ := smoothR_pos (m i)
  have hp : 0 ≤ precision a (m i) (D i) := by unfold precision; positivity
  have hx : 0 ≤ precision a (m i) (D i)*smoothR (m i)^C := by positivity
  have hu' : (1:ℝ) ≤ auxU k (m i) := by exact_mod_cast (show 1 ≤ auxU k (m i) from hu)
  refine ⟨hm, ?_, hsq, mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr' hE) hp, hz.trans ?_, ?_,
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr' hb') hp, ?_⟩
  · unfold precision
    exact (show (4:ℝ) ≤ m i by linarith).trans
      ((le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hd' (by positivity : 0 ≤ 2*a))).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr' hC)))
  · exact pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ m i) (by decide : 2 ≤ 4)
  · have hdR' : 4*((d+1:ℕ):ℝ) ≤ smoothR (m i)^(η-E) := hdR
    convert mul_le_mul_of_nonneg_left hdR'
      (show 0 ≤ precision a (m i) (D i)*smoothR (m i)^E by positivity) using 1
    · ring
    · rw [mul_assoc, ← Real.rpow_add hr₀] <;> ring_nf
  · rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      abs_of_pos (Real.rpow_pos_of_pos hr₀ _)] at huR
    have h101 : (auxU k (m i):ℝ)^101 ≤ 1/80 * smoothR (m i)^(β-1-C) := by
      simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using huR
    have h100 := one_le_pow₀ hu' (n := 100)
    have hbound : 40*(auxU k (m i):ℝ)*(((auxU k (m i))^100+1:ℕ):ℝ) ≤
        smoothR (m i)^(β-1-C) := by
      push_cast
      rw [pow_succ _ 100] at h101
      linarith only [h101, mul_le_mul_of_nonneg_left h100 (Nat.cast_nonneg (α := ℝ) (auxU k (m i)))]
    convert mul_le_mul_of_nonneg_left hbound hx using 1
    · ring
    · rw [mul_assoc, ← Real.rpow_add hr₀] <;> ring_nf

end Q484.Scales

