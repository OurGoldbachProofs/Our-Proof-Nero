import Q484.Curve.DiagonalOpen
import Q484.Curve.SchemeParameter
import Q484.Local.DualTranslate

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {R : Type} [CommRing R] [IsDomain R]

private theorem openDomain (X : Scheme.{0}) [IsIntegral X] (U : X.Opens) [Nonempty U] :
    IsDomain Γ(X,U) :=
  Function.Injective.isDomain (X.germToFunctionField U).hom
    (X.germToFunctionField_injective U)

theorem basicOpenDomain (b : R) (hb : b ≠ 0) :
    IsDomain Γ(Spec (.of R), PrimeSpectrum.basicOpen b) := by

  let X := Spec (.of R)
  let U : X.Opens := PrimeSpectrum.basicOpen b
  letI : Nonempty U := ⟨⟨(⊥ : PrimeSpectrum R),hb⟩⟩
  exact openDomain X U

variable (F : Type) [Field F] [Algebra F R]

theorem basicOpenFinite [Algebra.FiniteType F R] (b : R) (_hb : b ≠ 0) :
    letI : Algebra F Γ(Spec (.of R), PrimeSpectrum.basicOpen b) := sectionAlgebra (A := Over.mk (chartBase F R)) (PrimeSpectrum.basicOpen b)
    Algebra.FiniteType F Γ(Spec (.of R), PrimeSpectrum.basicOpen b) := by
  have hf : LocallyOfFiniteType (Over.mk (chartBase F R)).hom := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap F R)))
    apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let V : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen b
  have hu : IsAffineOpen V := by
    unfold V
    rw [← specBasic (.of R) b]
    exact (isAffineOpen_top (Spec (.of R))).basicOpen _
  exact curve_section_finite (X := Over.mk (chartBase F R)) (PrimeSpectrum.basicOpen b) hu

end
end Q484.Curve
