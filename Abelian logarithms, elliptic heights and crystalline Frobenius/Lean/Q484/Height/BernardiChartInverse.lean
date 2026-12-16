import Q484.Height.BernardiInverseT
import Q484.Height.BernardiSmallUnique
import Q484.Height.BernardiAnalyticBuild

namespace Q484.Height
open Filter Topology Q484.Signed

theorem bernardi_chart_inverse (p : ℕ) [Fact p.Prime]
    {W : WeierstrassCurve ℚ_[p]} {P : PowerSeries ℚ_[p]} (d : SigmaFormalChart W P)
    {I : Type*} {l : Filter I} {t w : I → ℚ_[p]}
    (ht : Tendsto t l (𝓝 0)) (hw : Tendsto w l (𝓝 0)) :
    Tendsto (fun i => bernardiInverseT p d (t i)) l (𝓝 0) ∧
    ∀ᶠ i in l, w i = t i^3 + W.a₂*t i^2*w i + W.a₄*t i*w i^2 + W.a₆*w i^3 →
      (bernardiAnalyticBuild d).t (bernardiInverseT p d (t i)) = t i ∧
      (bernardiAnalyticBuild d).w (bernardiInverseT p d (t i)) = w i := by
  obtain ⟨hc,hz,hr,_⟩ := bernardiInverseT_spec p d
  have hs : Tendsto (fun i => bernardiInverseT p d (t i)) l (𝓝 0) := by
    simpa only [hz,Function.comp_def] using hc.tendsto.comp ht
  have hv : Tendsto (fun i => (bernardiAnalyticBuild d).w (bernardiInverseT p d (t i)))
      l (𝓝 0) := (bernardiAnalyticBuild_w_tendsto d).comp hs
  refine ⟨hs,?_⟩
  filter_upwards [ht.eventually hr,hs.eventually (bernardiAnalyticBuild d).values,
    bernardi_small_unique W.a₂ W.a₄ W.a₆ ht hv hw] with i hi he hu eq
  have et : (bernardiAnalyticBuild d).t (bernardiInverseT p d (t i)) = t i := by
    rw [bernardiAnalyticBuild_t]
    exact hi
  refine ⟨et,hu ?_ eq⟩
  have e := he.2.2.1
  rw [et] at e
  exact e

end Q484.Height
