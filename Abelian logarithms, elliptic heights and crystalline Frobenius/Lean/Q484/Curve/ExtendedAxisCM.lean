import Q484.Curve.AxisCM
import Q484.Curve.ExtendedEnd
import Q484.Curve.PointCM

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)

variable [DecidableEq (AlgebraicClosure ℚ)] (A E : AbelianVariety ℚ)
  (e : A.pointsOver Ω ≃+ geometricTrace GeoPoints) (t₀ : E.pointsOver Ω ≃+ GeoPoints)
local notation "A₀" => ambientBase A.variety Ω
local notation "E₀" => ambientBase E.variety Ω
local notation "splitA" => (AddEquiv.trans (AddEquiv.symm (extendedPoints A)) e)
local notation "coordE" => (AddEquiv.trans (AddEquiv.symm (extendedPoints E)) t₀)

set_option maxHeartbeats 1200000 in
theorem extendedAxisCM
    (π : Fin 5 → (A₀ ⟶ E₀)) (u : Fin 5 → (E₀ ⟶ A₀))
    (hπ : ∀ i, IsMonHom (π i)) (hu : ∀ j, IsMonHom (u j))
    (proj : ∀ i (x : schemePoints A₀ (fieldSource Ω)),
      coordE (Additive.ofMul (x.toMul ≫ π i)) = (splitA x).val i)
    (axis : ∀ j (x : schemePoints E₀ (fieldSource Ω)),
      splitA (Additive.ofMul (x.toMul ≫ u j)) = tracePair j 0 (coordE x))
    (cm : ∀ g : E₀ ⟶ E₀, IsMonHom g → ∃ a b : ℤ,
      ∀ x : schemePoints E₀ (fieldSource Ω),
        coordE (Additive.ofMul (x.toMul ≫ g)) =
          a • coordE x + b • ellipticCM algebraicI algebraicI_sq (coordE x))
    (f : endRing A Ω) (i j : Fin 5) :
    ∃ a b : ℤ, ∀ x : GeoPoints, (e (f.val (e.symm (tracePair j 0 x)))).val i =
      a • x + b • ellipticCM algebraicI algebraicI_sq x := by
  obtain ⟨g, hg, h⟩ := extendedEnd A f
  obtain ⟨a, b, hab⟩ := axisCM splitA coordE (ellipticCM algebraicI algebraicI_sq)
    π u hπ hu proj axis cm g hg i j
  refine ⟨a, b, fun x => ?_⟩
  rw [← h]
  exact hab x

end
end Q484.Curve
