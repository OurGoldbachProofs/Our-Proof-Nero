import Q484.Height.BernardiComplexUnique
import Q484.Signed.SigmaPointValue
import Q484.Signed.SigmaRatio

namespace Q484.Height
open PowerSeries Q484.Signed Filter Topology

theorem bernardi_complex_curv (F T W : PowerSeries ℂ) (c : ℂ)
    (values : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ t w f d e : ℂ,
      SeriesValue z T t ∧ SeriesValue z W w ∧ SeriesValue z F f ∧
      SeriesValue z (derivative F) d ∧ SeriesValue z (derivative (derivative F)) e ∧
      w*(e*f-d^2) = -(t+c*w)*f^2) :
    W * sigmaCurv F = -(T+C c*W)*F^2 := by
  have he : W * (derivative (derivative F) * F) + (T+C c*W)*F^2 =
      W * (derivative F)^2 := by
    apply bernardi_complex_unique_of_exists
    filter_upwards [values] with z hz
    obtain ⟨t,w,f,d,e,ht,hw,hf,hd,he,eq⟩ := hz
    refine ⟨_,(hw.mul (he.mul hf)).add
      ((ht.add ((SeriesValue.const z c).mul hw)).mul (hf.pow 2)),?_⟩
    rw [show w*(e*f)+(t+c*w)*f^2 = w*d^2 by linear_combination eq]
    exact hw.mul (hd.pow 2)
  unfold sigmaCurv
  linear_combination he

end Q484.Height
