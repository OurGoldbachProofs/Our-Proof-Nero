import Q484.Height.BernardiEntire
import Q484.Height.BernardiComplexUnique
import Q484.Height.BernardiFWDiagMul
import Q484.Height.BernardiFWDiagTaylor
import Q484.Height.BernardiTaylorDiff
import Q484.Height.BernardiSeriesAdd

namespace Q484.Height
open PowerSeries Q484.Signed Filter Topology

theorem bernardi_entire_formal (F : PowerSeries ℂ) (f d : ℂ → ℂ)
    (hf : ∀ z, SeriesValue z F (f z)) (hd : ∀ z, SeriesValue z (derivative F) (d z))
    (fw : ∀ z v q, BernardiEntireIdentity f d z v q)
    (u v : ℂ) : ReciprocalFactor F u v := by
  unfold ReciprocalFactor
  rw [eq_sub_iff_add_eq]
  apply diag_ext
  intro s
  simp only [bernardiTaylor_derivative,diag_add,diag_mul,diag_C,diag_bernardiTaylor,add_zero]
  exact bernardi_complex_unique_of_exists (Eventually.of_forall
    (bernardi_entire_line F f d hf hd fw u v s))

end Q484.Height
