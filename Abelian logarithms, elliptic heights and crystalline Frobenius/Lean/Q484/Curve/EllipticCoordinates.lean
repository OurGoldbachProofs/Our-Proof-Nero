import Q484.Curve.KummerNatural
import Q484.Curve.LocalCompletion
import Q484.Geometry.Abelian
import Q484.Geometry.Galois

namespace Q484.Curve
open Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section

def ellipticFieldArrow {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    (φ : K →+* L) : Over.mk (fieldSpecMap ℚ L) ⟶ Over.mk (fieldSpecMap ℚ K) :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ)) (by
    change Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ K)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ L))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact map_ratCast φ x)

/-- A single identification of the scheme and affine point functors in characteristic zero. -/
structure EllipticCoordinates (E : AbelianVariety ℚ) where
  t : ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K],
    E.pointsOver K ≃+ (descentCurve K).Point
  natural : ∀ {K L : Type} [Field K] [CharZero K] [DecidableEq K]
    [Field L] [CharZero L] [DecidableEq L] (φ : K →+* L) (x : E.pointsOver K),
    descentPointMap φ (t K x) =
      t L (restrictPoints E.variety (ellipticFieldArrow φ) x)

namespace EllipticCoordinates
variable {E : AbelianVariety ℚ} (c : EllipticCoordinates E)
local notation "Ω" => AlgebraicClosure ℚ

theorem ht [DecidableEq Ω] (σ : Ω ≃ₐ[ℚ] Ω) (x : E.pointsOver Ω) :
    descentPointMap σ.toRingEquiv.toRingHom (c.t Ω x) = c.t Ω (σ • x) :=
  c.natural σ.toRingEquiv.toRingHom x

abbrev e₅ [DecidableEq DescentCompletion] :
    E.pointsOver DescentCompletion ≃+ (descentCurve DescentCompletion).Point :=
  c.t DescentCompletion

abbrev e₁ [DecidableEq ℚ_[2]] :
    E.pointsOver ℚ_[2] ≃+ (descentCurve ℚ_[2]).Point :=
  c.t ℚ_[2]

end EllipticCoordinates
end
end Q484.Curve
