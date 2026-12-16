import Q484.Curve.ExtendedEnd
import Q484.Curve.PointCM
import Q484.Rank.PowerBaseObject
import Q484.Geometry.Milne

namespace Q484.Curve
open Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)

theorem ellipticSurjective [DecidableEq Ω] (E : AbelianVariety ℚ)
    (t : E.pointsOver Ω ≃+ GeoPoints)
    (milne : (powerBaseObject E).MilneFiniteFlat) :
    ∀ n : ℕ, 0 < n → Function.Surjective (fun x : GeoPoints => n • x) := by
  intro n hn x
  obtain ⟨hf, hflat⟩ := milne n hn
  have := (powerBaseObject E).finite_flat_onto ((powerBaseObject E).multiplication n).left
  let e : (powerBaseObject E).points ≃+ GeoPoints := (extendedPoints E).symm.trans t
  obtain ⟨y, hy⟩ := (powerBaseObject E).multiplication_surjective n (e.symm x)
  refine ⟨e y, ?_⟩
  exact (map_nsmul e n y).symm.trans ((congrArg e hy).trans (e.apply_symm_apply x))

end
end Q484.Curve
