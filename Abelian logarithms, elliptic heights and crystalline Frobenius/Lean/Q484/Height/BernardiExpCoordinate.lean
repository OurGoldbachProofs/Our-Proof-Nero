import Q484.Height.BernardiAnalyticIdentity
import Q484.Height.BernardiActualLog
import Q484.Height.BernardiExpLocalAdd

namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical

variable (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    [TopologicalSpace (W.map (Int.castRingHom ℚ_[p])).Point]
    [IsTopologicalAddGroup (W.map (Int.castRingHom ℚ_[p])).Point]

theorem bernardi_exp_coordinate (origin : BernardiOrigin W p)
    (e : ℚ_[p] → (W.map (Int.castRingHom ℚ_[p])).Point)
    (he : Filter.map e (𝓝 0) = 𝓝 0)
    (ha : ∀ᶠ z : ℚ_[p] × ℚ_[p] in 𝓝 0, e (z.1+z.2) = e z.1 + e z.2)
    (a : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])))
    (ht : ∀ᶠ z in 𝓝 0, a.t z = bernardiProjectiveT W p
      (bernardiActualX W p (e z)) (bernardiActualY W p (e z))) :
    ∀ᶠ z : (W.map (Int.castRingHom ℚ_[p])).Point × (W.map (Int.castRingHom ℚ_[p])).Point
        in 𝓝 0, bernardiActualLog W p d (z.1+z.2) =
          bernardiActualLog W p d z.1 + bernardiActualLog W p d z.2 := by
  let D := bernardiChartMap (algebraMap ℚ ℚ_[p]) d
  have hl : ∀ᶠ z in 𝓝 0, bernardiActualLog W p d (e z) = z := by
    filter_upwards [ht,bernardi_analytic_identity a D,(bernardiInverseT_spec p D).2.2.2]
      with z hz hu hi
    unfold bernardiActualLog
    rw [← hz,hu.1]
    exact hi
  refine bernardi_exp_local_add e _ (bernardi_actual_log W p d origin).1 ha hl ?_
  rw [← he,Filter.eventually_map]
  filter_upwards [hl] with z hz
  exact congrArg e hz

end Q484.Height
