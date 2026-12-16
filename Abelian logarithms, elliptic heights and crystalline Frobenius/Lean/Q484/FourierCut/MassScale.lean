import Q484.FourierCut.MassBits
import Q484.Scales.Paper

namespace Q484.FourierCut
open Filter Q484.Scales

/-- The degree here is exactly the degree used by tensor_letter_control.
The leading constants depend only on the chart and the polynomial phase. -/
theorem tensor_mass_scale {m D : ℕ → ℕ} (scale : PaperScale m D)
    {a C c : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (s D₀ d₀ z q : ℕ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let P := precision a (m i) (D i)
      ∀ M p h r w : ℕ, (M : ℝ) ≤ P * R ^ C → (p : ℝ) ≤ P * R ^ C →
        (h : ℝ) ≤ P * R ^ C → (r : ℝ) ≤ P * R ^ C → (w : ℝ) ≤ R ^ c →
        (massBits s (D₀ + d₀ * (M+1) + 1 + 1 + M*z) M p h q r w : ℝ) ≤
          P * R ^ (C + c + 1) := by
  let A : ℝ := D₀ + 2 * (d₀ : ℝ) + 2 + z
  let B : ℝ := ((s : ℝ) + 1) * A + q + 6
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop B)]
    with i hm hd hr hb
  intro R P M p h r w hM hp hh hu hw
  have hR : 1 ≤ R := hr
  have hR' : 0 < R := smoothR_pos _
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
    (Real.one_le_rpow (by exact_mod_cast hd) (by positivity))
  let T := P * R ^ C
  have ht : 1 ≤ T := one_le_mul_of_one_le_of_one_le hP (Real.one_le_rpow hR hC)
  have ht' : 0 ≤ T := zero_le_one.trans ht
  have hv : 1 ≤ R ^ c := Real.one_le_rpow hR hc
  have hv' : T ≤ T * R ^ c := le_mul_of_one_le_right ht' hv
  have hdeg : ((D₀ + d₀ * (M+1) + 1 + 1 + M*z : ℕ) : ℝ) ≤ A * T := by
    push_cast
    unfold A
    change (M : ℝ) ≤ T at hM
    linarith only [ht, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) D₀),
      mul_le_mul_of_nonneg_left (show (M : ℝ) + 1 ≤ 2 * T by linarith only [hM, ht])
        (Nat.cast_nonneg (α := ℝ) d₀),
      mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg (α := ℝ) z)]
  have hdeg' := hdeg.trans (mul_le_mul_of_nonneg_left hv' (by unfold A; positivity))
  have hw' := mul_le_mul hw hdeg (Nat.cast_nonneg _) (by positivity)
  have hq := mul_le_mul_of_nonneg_left (hM.trans hv') (Nat.cast_nonneg (α := ℝ) q)
  have hs := mul_le_mul_of_nonneg_left hdeg' (Nat.cast_nonneg (α := ℝ) s)
  rw [Real.rpow_add hR', Real.rpow_one, Real.rpow_add hR', ← mul_assoc, ← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show B ≤ R from hb)
    (show 0 ≤ T * R ^ c by positivity))
  unfold massBits B
  push_cast at hw' hs ⊢
  linarith only [hs, hw', hq, hp.trans hv', hh.trans hv', hu.trans hv', ht.trans hv']

/-- The Taylor order is the paper's ceiling. The other bit counts may
use the same envelope, including its rounding error. -/
theorem paper_mass_scale {m D : ℕ → ℕ} (scale : PaperScale m D)
    {a C c : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (s D₀ d₀ z q : ℕ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let M := ⌈(m i : ℝ) * R ^ C⌉₊
      ∀ p h r w : ℕ, p ≤ M → h ≤ M → r ≤ M → w ≤ ⌈R ^ c⌉₊ →
        (massBits s (D₀ + d₀ * (M+1) + 1 + 1 + M*z) M p h q r w : ℝ) ≤
          precision a (m i) (D i) * R ^ (C + c + 3) := by
  filter_upwards [tensor_mass_scale scale ha (show 0 ≤ C + 1 by positivity)
    (show 0 ≤ c + 1 by positivity) s D₀ d₀ z q,
    scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2)] with i hi hm hd hr
  intro R M p h r w hp hh hu hw
  have hR : 2 ≤ R := hr
  have hR' : 1 ≤ R := by linarith
  have hceil (x : ℝ) (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ x * R := by
    have hh' := Nat.ceil_lt_add_one (zero_le_one.trans hx)
    linarith only [hh', hx, mul_le_mul_of_nonneg_left hR (zero_le_one.trans hx)]
  have hM : (M : ℝ) ≤ precision a (m i) (D i) * R ^ (C + 1) := by
    rw [Real.rpow_add (show 0 < R from smoothR_pos _), Real.rpow_one, ← mul_assoc]
    refine (hceil _ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
      (Real.one_le_rpow hR' hC))).trans ?_
    have hmp : (m i : ℝ) ≤ precision a (m i) (D i) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _)
        (Real.one_le_rpow (by exact_mod_cast hd) (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmp
      (Real.rpow_nonneg (zero_le_one.trans hR') _)) (zero_le_one.trans hR')
  rw [show C + c + 3 = C + 1 + (c + 1) + 1 by ring]
  refine hi M p h r w hM ((Nat.cast_le.mpr hp).trans hM) ((Nat.cast_le.mpr hh).trans hM)
    ((Nat.cast_le.mpr hu).trans hM) ?_
  change (w : ℝ) ≤ R ^ (c + 1)
  rw [Real.rpow_add (show 0 < R from smoothR_pos _), Real.rpow_one]
  exact (Nat.cast_le.mpr hw).trans (hceil _ (Real.one_le_rpow hR' hc))

end Q484.FourierCut
