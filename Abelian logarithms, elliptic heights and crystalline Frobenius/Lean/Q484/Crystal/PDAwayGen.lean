import Q484.Crystal.PDLocEquation

namespace Q484.Crystal
open WeierstrassCurve.Affine Polynomial KaehlerDifferential
noncomputable section
variable {R : Type*} [CommRing R] (V : WeierstrassCurve.Affine R)

def pdFy : V.CoordinateRing :=
  2 * AdjoinRoot.root V.polynomial +
  algebraMap R V.CoordinateRing V.a₁ * AdjoinRoot.of V.polynomial X +
  algebraMap R V.CoordinateRing V.a₃

def pdFx : V.CoordinateRing :=
  algebraMap R V.CoordinateRing V.a₁ * AdjoinRoot.root V.polynomial -
    (3 * (AdjoinRoot.of V.polynomial X)^2 +
    2 * algebraMap R V.CoordinateRing V.a₂ * AdjoinRoot.of V.polynomial X +
    algebraMap R V.CoordinateRing V.a₄)

theorem pdPartialsCoprime [V.IsElliptic] : IsCoprime (pdFx V) (pdFy V) :=
  smooth_partials_coprime _ (pdLocEquation V V.CoordinateRing)

variable (A : Type*) [CommRing A] [Algebra R A] [Algebra V.CoordinateRing A]
    [IsScalarTower R V.CoordinateRing A]

theorem pdAwayGen_x [IsLocalization.Away (pdFy V) A] :
    ∀ w : (KaehlerDifferential R A), ∃ c : A, c • D R A (pdLocX V A) = w := by
  apply pdLocGen_x V A (Submonoid.powers (pdFy V)) (pdLocEquation V A)
  have h := IsLocalization.map_units A
    (⟨pdFy V,1,pow_one _⟩ : Submonoid.powers (pdFy V))
  change IsUnit (algebraMap V.CoordinateRing A (pdFy V)) at h
  simp only [pdFy,map_add,map_mul,map_ofNat,← IsScalarTower.algebraMap_apply] at h
  exact h

theorem pdAwayGen_y [IsLocalization.Away (pdFx V) A] :
    ∀ w : (KaehlerDifferential R A), ∃ c : A, c • D R A (pdLocY V A) = w := by
  apply pdLocGen_y V A (Submonoid.powers (pdFx V)) (pdLocEquation V A)
  have h := IsLocalization.map_units A
    (⟨pdFx V,1,pow_one _⟩ : Submonoid.powers (pdFx V))
  change IsUnit (algebraMap V.CoordinateRing A (pdFx V)) at h
  simp only [pdFx,map_sub,map_add,map_mul,map_pow,map_ofNat,← IsScalarTower.algebraMap_apply] at h
  exact h

end
end Q484.Crystal


