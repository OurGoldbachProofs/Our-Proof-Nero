import Q484.Height.BernardiAnalytic
import Q484.Signed.SigmaEllipticValues
import Q484.Signed.SigmaInverse

namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed
noncomputable section

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ_[p]}
    {P : PowerSeries ℚ_[p]} (d : SigmaFormalChart W P)

private theorem chartZeroValue (F : PowerSeries ℚ_[p]) (h : constantCoeff F = 0) :
    SeriesValue 0 F 0 := by
  have e (n : ℕ) : coeff n F * (0 : ℚ_[p]) ^ n = 0 := by
    cases n <;> simp [coeff_zero_eq_constantCoeff,h]
  constructor <;> simp [e]

private theorem chartLocalValues :
    ∀ᶠ z : ℚ_[p] in 𝓝 0,
      SeriesValue z d.t (∑' n, coeff n d.t * z^n) ∧
      SeriesValue z d.w (∑' n, coeff n d.w * z^n) ∧
      (z ≠ 0 → (∑' n, coeff n d.w * z^n) ≠ 0) := by
  have dw := sigma_chart_derivative_w W d.t d.w d.zero_t d.zero_w d.equation d.tangent
  obtain ⟨_,_,_,_,h⟩ := sigma_ode_radius p W.a₂ W.a₄ W.a₆ d.t d.w d.zero_t d.zero_w d.tangent dw
  have ht : coeff 1 d.t = 1 := by
    have hh := congrArg (coeff 0) d.tangent
    rw [coeff_derivative] at hh
    simpa [coeff_zero_eq_constantCoeff,d.zero_t,d.zero_w] using hh
  filter_upwards [sigma_chart_values d.zero_t ht d.equation
    (fun n => (h n).1) (fun n => (h n).2)] with z hz
  by_cases ne : z = 0
  · subst z
    have t := chartZeroValue d.t d.zero_t
    have w := chartZeroValue d.w d.zero_w
    rw [t.1.tsum_eq,w.1.tsum_eq]
    exact ⟨t,w,fun h => False.elim (h rfl)⟩
  obtain ⟨a,b,ha,hb,_,nb⟩ := hz ne
  rw [ha.1.tsum_eq,hb.1.tsum_eq]
  exact ⟨ha,hb,fun _ => nb⟩

private theorem chartDiffValues {z t w : ℚ_[p]} (ht : SeriesValue z d.t t)
    (hw : SeriesValue z d.w w) :
    ∃ a b, SeriesValue z (derivative d.t) a ∧ SeriesValue z (derivative d.w) b ∧
      a*w-t*b = -2*w := by
  have e := sigma_chart_equation_value d.equation ht hw
  rw [d.tangent,sigma_chart_derivative_w W d.t d.w d.zero_t d.zero_w d.equation d.tangent]
  refine ⟨1 - W.a₂*t^2 - 2*W.a₄*t*w - 3*W.a₆*w^2,
    3*t^2 + 2*W.a₂*t*w + W.a₄*w^2, ?_, ?_, ?_⟩
  · simpa only [map_one,map_neg,map_ofNat,neg_mul,sub_eq_add_neg] using
      (((SeriesValue.const z 1).add ((SeriesValue.const z (-W.a₂)).mul (ht.pow 2))).add
        ((((SeriesValue.const z (-2)).mul (SeriesValue.const z W.a₄)).mul ht).mul hw)).add
        (((SeriesValue.const z (-3)).mul (SeriesValue.const z W.a₆)).mul (hw.pow 2))
  · simpa only [map_ofNat] using
      (((SeriesValue.const z 3).mul (ht.pow 2)).add
        ((((SeriesValue.const z 2).mul (SeriesValue.const z W.a₂)).mul ht).mul hw)).add
        ((SeriesValue.const z W.a₄).mul (hw.pow 2))
  · linear_combination 3*e

def bernardiAnalyticBuild : BernardiAnalytic W where
  T := d.t
  W := d.w
  t z := ∑' n, coeff n d.t * z^n
  w z := ∑' n, coeff n d.w * z^n
  zero_t := (chartZeroValue d.t d.zero_t).1.tsum_eq
  zero_w := (chartZeroValue d.w d.zero_w).1.tsum_eq
  punctured := (chartLocalValues d).mono fun _ h => h.2.2
  values := by
    filter_upwards [chartLocalValues d] with z hz
    exact ⟨hz.1,hz.2.1,sigma_chart_equation_value d.equation hz.1 hz.2.1,
      chartDiffValues d hz.1 hz.2.1⟩

theorem bernardiAnalyticBuild_t : (bernardiAnalyticBuild d).t = d.parameter := rfl

theorem bernardiAnalyticBuild_w_tendsto :
    Tendsto (bernardiAnalyticBuild d).w (𝓝 0) (𝓝 0) := by
  have h : ∀ᶠ z in 𝓝 (0 : ℚ_[p]), SeriesValue z d.w ((bernardiAnalyticBuild d).w z) :=
    (chartLocalValues d).mono fun _ hz => hz.2.1
  have ht := (bernardi_series_at h).analyticAt.continuousAt.tendsto
  rwa [(bernardiAnalyticBuild d).zero_w] at ht

end
end Q484.Height
