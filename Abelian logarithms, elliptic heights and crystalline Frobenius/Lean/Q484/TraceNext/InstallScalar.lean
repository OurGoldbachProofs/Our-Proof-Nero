import Q484.TraceFull.FloorScale
import Q484.Scales.Absorption

namespace Q484.TraceNext
open Q484.Scales Q484.TraceFull Filter Asymptotics
set_option maxHeartbeats 1400000

/-- Use twice the radius in the local box construction. All powers there
are bounded at the smaller installation radius by doubling the exponent. -/
theorem installScalar {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {a z E : ℝ} (ha : 0 < a) (hz : 0 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E) :
    ∀ᶠ i in atTop,
      let m := M i
      let R := smoothR m
      ∀ Q Pwide : ℝ, (m : ℝ) ≤ Q → Q ≤ (m : ℝ)*D i^(2*a) → Pwide ≤ Q →
        Pwide ≤ precision (2*a) m ⌊D i⌋₊ ∧
        2 ≤ (2 : ℝ)^(m^8) ∧
        (2 : ℝ)^(Q*R^E) ≤ (2 : ℝ)^(m^8) ∧
        3*R ≤ (2 : ℝ)^(m^8) ∧
        (2 : ℝ)^(Pwide*(2*R)^(2*(z+1)+1)) ≤ (2 : ℝ)^(m^10) ∧
        (2*R)^z ≤ (m : ℝ) := by
  have h := floor_scale hm hd hr hl
  filter_upwards [h.precision_square (2*a) E, floor_compare hd,
    hd.eventually (eventually_ge_atTop 4), hm.eventually (eventually_ge_atTop 4),
    (smooth_top.comp hm).eventually (eventually_ge_atTop 2)] with i hs hf h4 hm4 hr2
  intro m R Q Pwide hq hQ hw
  have hf2 : 2 ≤ (⌊D i⌋₊ : ℝ) := by linarith only [h4,hf.2.2]
  have hd2 : D i ≤ (⌊D i⌋₊ : ℝ)^(2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith only [hf2,hf.2.2]
  have hu := Real.rpow_le_rpow (by linarith : 0 ≤ D i) hd2 (by positivity : 0 ≤ 2*a)
  rw [← Real.rpow_mul (Nat.cast_nonneg (α := ℝ) ⌊D i⌋₊)] at hu
  have hprec : Q ≤ precision (2*a) m ⌊D i⌋₊ :=
    hQ.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  have hm' : 4 ≤ (m : ℝ) := by unfold m; exact_mod_cast hm4
  have hm1 : 1 ≤ (m : ℝ) := by linarith
  have hR : 2 ≤ R := hr2
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hQ0 : 0 ≤ Q := (Nat.cast_nonneg _).trans hq
  have hsq : Q*R^E ≤ (m : ℝ)^2 :=
    (mul_le_mul_of_nonneg_right hprec (by positivity : 0 ≤ R^E)).trans hs
  have hRm : R^E ≤ (m : ℝ) := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < m by linarith)
    rw [← sq]
    exact (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ R^E)).trans hsq
  have hdouble (t : ℝ) (ht : 0 ≤ t) (hle : 2*t ≤ E) : (2*R)^t ≤ R^E := by
    calc
      _ ≤ (R^(2 : ℝ))^t := Real.rpow_le_rpow (by positivity)
        (by rw [Real.rpow_two,sq]; exact mul_le_mul_of_nonneg_right hR hR0.le) ht
      _ = R^(2*t) := (Real.rpow_mul hR0.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR1 hle
  have hcap (l : ℕ) (hl' : 2 ≤ l) : (2 : ℝ)^((m : ℝ)^2) ≤ (2 : ℝ)^(m^l) := by
    rw [← Nat.cast_pow, Real.rpow_natCast]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.pow_le_pow_right (by omega : 0 < m) hl')
  have hbase : (m : ℝ)^2 ≤ (2 : ℝ)^((m : ℝ)^2) := by
    rw [← Nat.cast_pow, Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := m^2)).le
  have hR' : R ≤ (m : ℝ) := by
    refine le_trans ?_ hRm
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR1
      (show (1 : ℝ) ≤ E by linarith)
  refine ⟨hw.trans hprec,?_,?_,?_,?_,(hdouble z hz (by linarith)).trans hRm⟩
  · exact (show (2 : ℝ) ≤ (m : ℝ)^2 by nlinarith).trans
      (hbase.trans (hcap 8 (by decide)))
  · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hsq).trans
      (hcap 8 (by decide))
  · exact (show 3*R ≤ (m : ℝ)^2 by nlinarith).trans (hbase.trans (hcap 8 (by decide)))
  · refine le_trans ?_ (hcap 10 (by decide))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact (mul_le_mul hw (hdouble _ (by linarith) hE) (by positivity) hQ0).trans hsq

end Q484.TraceNext
