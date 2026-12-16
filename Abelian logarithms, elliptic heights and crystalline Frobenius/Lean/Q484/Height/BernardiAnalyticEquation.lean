import Q484.Height.BernardiSeriesUnique
import Q484.Signed.SigmaPointValue

namespace Q484.Height
open Q484.Signed PowerSeries Filter Topology

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]

theorem bernardi_analytic_equation (E : WeierstrassCurve K) (T W : PowerSeries K)
    (h : ∀ᶠ z in 𝓝 (0 : K), ∃ t w, SeriesValue z T t ∧ SeriesValue z W w ∧
      w = t^3 + E.a₂*t^2*w + E.a₄*t*w^2 + E.a₆*w^3) :
    W = T^3 + C E.a₂*T^2*W + C E.a₄*T*W^2 + C E.a₆*W^3 := by
  apply bernardi_series_unique_of_exists
  filter_upwards [h] with z hz
  obtain ⟨t, w, ht, hw, he⟩ := hz
  refine ⟨w, hw, ?_⟩
  rw [he]
  exact (((ht.pow 3).add (((SeriesValue.const z E.a₂).mul (ht.pow 2)).mul hw)).add
    (((SeriesValue.const z E.a₄).mul ht).mul (hw.pow 2))).add
    ((SeriesValue.const z E.a₆).mul (hw.pow 3))

end Q484.Height
