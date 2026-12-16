import Q484.Upper.NodeSharpTargets

namespace Q484.Upper
open Q484.Main Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical

set_option maxHeartbeats 2500000 in
theorem nodeSharpDirect {m D : ℕ → ℕ} (scale : PaperScale m D)
    {a : ℝ} (ha : 0 < a) (k d : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ i in atTop,
      ∀ {ι : Type} [Fintype ι] {w c : ℕ}
        (r₀ : (Fin k → Fin d) ≃ ι) (target : (Fin k → Fin d) → ℂ)
        (A : Matrix ι (Fin w) ℤ) (B : Matrix (Fin w) ι ℤ)
        (enum : Fin c ≃ ι) (u : Fin w → ℂ),
      w ≤ d^k → B * A = 1 →
      (∀ j, ‖fun t => A (enum t) j‖ ≤ (2 : ℝ)^((m i)^2)) →
      (∀ j, sideMultiplier (fun j => ‖fun t => A (enum t) j‖) (D i) (2*a*k) (1/2) j ≤ m i) →
      (∀ j, ‖u j‖ ≤ (2 : ℝ)^((m i)^2)) →
      (∀ g, ‖target g - ∑ j, (A (r₀ g) j : ℂ)*u j‖ ≤ ((2 : ℝ)^(m i ^ 4))⁻¹) →
      GridSharpTargets (m i) (D i) a r₀ target A enum
        ((2 : ℝ)^(-4*precision a (m i) (D i)*smoothR (m i)^T)) := by
  filter_upwards [nodeSharpTargets scale ha k d T hT, scale.precision_square a T,
    scale.m_top.eventually (eventually_ge_atTop 4)] with i grid hp hm
  intro ι _ w c r₀ target A B enum u hw hBA hA hq hu ht
  refine grid r₀ target A B enum u hw hBA hA hq hu (fun g => (ht g).trans ?_)
  have hm' : 4 ≤ (m i : ℝ) := by exact_mod_cast hm
  have hm8 : 8 ≤ (m i : ℝ)^2 := by nlinarith
  have h4 : 8 * (m i : ℝ)^2 ≤ (m i : ℝ)^4 := by
    simpa only [← pow_add] using mul_le_mul_of_nonneg_right hm8 (sq_nonneg (m i : ℝ))
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = (2 : ℝ)^(-((m i ^ 4 : ℕ) : ℝ) + 1) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith only [hp, hm8, h4]

end Q484.Upper
