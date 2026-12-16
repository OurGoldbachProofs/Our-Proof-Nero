import Q484.ThetaPlace.Spaces
import Q484.CompareFull.Four
namespace Q484.QuantTheta
open Q484.CompareFull Q484.MovingCompare Q484.Scales Filter Asymptotics
open scoped Classical
def Close (θ : ℝ) {k d N : ℕ} (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
    (D η ε : ℝ) (y : (Fin k → Fin d) → ℂ) : Prop :=
  ∃ W : Submodule ℚ ((Fin k → Fin d) → ℚ), Q484.ThetaPlace.satisfies θ S D η W ∧
    Metric.infDist (WithLp.toLp 2 y)
      (complexSpace W : Set (EuclideanSpace ℂ (Fin k → Fin d))) ≤ ε

theorem fourBoth {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)

    {b : ℕ → ℝ} (hb : ∀ᶠ i in atTop, 1 ≤ b i)
    (hlog : (fun i => Real.log (b i)) =o[atTop] (fun i => Real.log (D i))) (t : ℝ) :
    ∀ᶠ j in atTop, ∀ {N : ℕ} (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
      (y : (Fin k → Fin d) → ℂ), Four S (D j) (b j) (M j) y →
      let P := (M j:ℝ)*(D j)^((1+θ)*exponent d k)
      Close θ S (D j) (1/2) ((2:ℝ)^(-2*P)) y ∧
      Close θ S (D j) (1/2) ((2:ℝ)^(-(P*smoothR (M j)^t))) y := by
  have hk₀ : 0 < k := by omega
  have ha : 0 < exponent d k := by unfold exponent; positivity
  have hpos : 0 < (1+θ)*exponent d k / 2 := by positivity
  filter_upwards [hd.eventually (eventually_ge_atTop 1), testBudget hdim hk₀ hb hlog hd, testDistance hm hd hr hl hpos t] with j hdj budget dist
  rw [show 2 * ((1+θ)*exponent d k / 2) = (1+θ)*exponent d k by ring] at dist
  rintro N S y ⟨W,w,hw,v,hv,hidx,hclose⟩
  have h : Q484.ThetaPlace.satisfies θ S (D j) (1/2) W := by
    obtain ⟨n,hn,v',hb'⟩ := budget N S W w hw v hv hidx
    refine ⟨n,hn,v',le_trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hdj ?_) (by positivity)) hb'⟩
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [ht1] : 1+θ ≤ 2) ha.le)
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  exact ⟨⟨W,h,hclose.trans dist.1⟩,⟨W,h,hclose.trans dist.2⟩⟩


#print axioms fourBoth
end Q484.QuantTheta
