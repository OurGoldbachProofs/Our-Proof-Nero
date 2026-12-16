import Q484.ExtensionsFull.GenericTargets

namespace Q484.ExtensionsFull
open Q484.Upper
open Q484.Main Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical

set_option maxHeartbeats 2500000 in
theorem nodeSharpDirectEta (η : ℝ) (hη : 0 < η) {m D : ℕ → ℕ} (scale : PaperScale m D)
    {a : ℝ} (ha : 0 < a) (k d : ℕ) (T : ℝ) (hT : 0 ≤ T) (T' : ℝ) (hT' : T < T') :
    ∀ᶠ i in atTop,
      ∀ {ι : Type} [Fintype ι] {w c : ℕ}
        (r₀ : (Fin k → Fin d) ≃ ι) (target : (Fin k → Fin d) → ℂ)
        (A : Matrix ι (Fin w) ℤ) (B : Matrix (Fin w) ι ℤ)
        (enum : Fin c ≃ ι) (u : Fin w → ℂ),
      w ≤ d^k → B * A = 1 →
      (∀ j, ‖fun t => A (enum t) j‖ ≤ (2 : ℝ)^((m i)^2)) →
      (∀ j, sideMultiplier (fun j => ‖fun t => A (enum t) j‖) (D i) (2*a*k) η j ≤ m i) →
      (∀ j, ‖u j‖ ≤ (2 : ℝ)^((m i)^2)) →
      (∀ g, ‖target g - ∑ j, (A (r₀ g) j : ℂ)*u j‖ ≤ (2 : ℝ)^(-precision a (m i) (D i)*smoothR (m i)^T')) →
      GridSharpTargetsEta η (m i) (D i) a r₀ target A enum
        ((2 : ℝ)^(-4*precision a (m i) (D i)*smoothR (m i)^T)) := by
  filter_upwards [nodeSharpTargetsEta η hη scale ha k d T hT,
    scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop (sub_pos.mpr hT')).comp (smooth_top.comp scale.m_top)).eventually
      (eventually_ge_atTop 5)] with i grid hm hd hr hgap
  intro ι _ w c r₀ target A B enum u hw hBA hA hq hu ht
  refine grid r₀ target A B enum u hw hBA hA hq hu (fun g => (ht g).trans ?_)
  have hr' : 1 ≤ smoothR (m i) := hr
  have hp : 1 ≤ precision a (m i) (D i) := by
    unfold precision
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
      (Real.one_le_rpow (by exact_mod_cast hd) (by positivity))
  have hpR := one_le_mul_of_one_le_of_one_le hp (Real.one_le_rpow hr' hT)
  have gap : 5 ≤ smoothR (m i)^(T'-T) := hgap
  have h5 := mul_le_mul_of_nonneg_left gap (zero_le_one.trans hpR)
  rw [mul_assoc _ _ (smoothR (m i)^(T'-T)), ← Real.rpow_add (smoothR_pos (m i)),
    show T + (T' - T) = T' by ring] at h5
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  conv_lhs => rhs; rw [← Real.rpow_one (2 : ℝ)]
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [h5, hpR]

end Q484.ExtensionsFull
