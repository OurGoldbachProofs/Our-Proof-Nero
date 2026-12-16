import Q484.Height.BernardiDiscModel
import Q484.Height.BernardiChartQ
import Q484.Height.BernardiChartMap
import Q484.Signed.SigmaEllipticValues

namespace Q484.Height
open PowerSeries Q484.Signed WeierstrassCurve.Affine

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem bernardi_log_point (W : WeierstrassCurve.Affine ℤ)
    (hW : W.Δ ≠ 0)
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    (x y : ℚ) (he : (W.map (Int.castRingHom ℚ)).Equation x y)
    (z : K) (b : K) (hb : b = ((y + ((W.a₁ : ℚ)*x + W.a₃)/2 : ℚ) : K))
    (hn : b ≠ 0)
    (ht : SeriesValue z (bernardiChartMap (algebraMap ℚ K) d).t (-(x : K)/b))
    (hw : SeriesValue z (bernardiChartMap (algebraMap ℚ K) d).w (-1/b)) :
    ∃ Q, (bernardiChartMap (algebraMap ℚ K) d).atPoint z Q ∧ sigmaPointX Q = (x : K) := by
  letI := bernardi_curve_elliptic W hW K
  have hx : (-(x : K)/b)/(-1/b) = (x : K) := by field_simp
  have hy : (-1 : K)/(-1/b) = b := by field_simp
  have eq := (bernardi_complete_square W x y).mp he
  generalize y + ((W.a₁ : ℚ)*x + W.a₃)/2 = y₀ at eq hb
  rw [equation_iff] at eq
  have ec := congrArg (algebraMap ℚ K) eq
  have h : ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.Nonsingular
      ((-(x : K)/b)/(-1/b)) (-1/(-1/b)) := by
    rw [hx,hy,hb,← equation_iff_nonsingular,equation_iff]
    simp only [map_add, map_mul, map_pow, map_neg, map_sub] at ec
    exact ec
  exact ⟨Point.some _ _ h,⟨_,_,ht,hw,div_ne_zero (neg_ne_zero.mpr one_ne_zero) hn,h,rfl⟩,hx⟩

end Q484.Height
