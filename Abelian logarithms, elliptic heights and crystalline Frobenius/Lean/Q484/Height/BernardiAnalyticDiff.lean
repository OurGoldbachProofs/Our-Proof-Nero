import Q484.Height.BernardiSeriesUnique
import Q484.Signed.SigmaPointValue

namespace Q484.Height
open Filter Topology PowerSeries Q484.Signed

theorem bernardi_analytic_diff {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    (T W : PowerSeries K)
    (h : ∀ᶠ z in 𝓝 (0 : K), ∃ t w a b,
      SeriesValue z T t ∧ SeriesValue z W w ∧
      SeriesValue z (derivative T) a ∧ SeriesValue z (derivative W) b ∧
      a*w - t*b = -2*w) :
    derivative T * W - T * derivative W = -2 * W := by
  apply bernardi_series_unique_of_exists
  filter_upwards [h] with z hz
  obtain ⟨t,w,a,b,ht,hw,ha,hb,e⟩ := hz
  refine ⟨a*w - t*b, ?_, ?_⟩
  · simpa only [map_neg, map_one, neg_one_mul, sub_eq_add_neg] using
      (ha.mul hw).add ((SeriesValue.const z (-1 : K)).mul (ht.mul hb))
  · rw [e]
    simpa only [map_neg, map_ofNat] using (SeriesValue.const z (-2 : K)).mul hw

end Q484.Height
