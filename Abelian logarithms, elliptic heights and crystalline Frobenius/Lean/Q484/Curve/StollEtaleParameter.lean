import Q484.Curve.StollArcFraction
import Q484.Curve.StollResidueParameter
import Q484.Curve.StollEtaleParameterRing
import Q484.Geometry.EtaleSmooth

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Polynomial
attribute [local instance] sectionAlgebra Lie.localAlgebra
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [IsAlgClosed k]

theorem stollEtaleParameter (C : Over (Spec (.of k))) [IsIntegral C.left]
    [Smooth C.hom] (x : fieldSource k ⟶ C) [IsDiscreteValuationRing (stollStalk C x)]
    (π : stollStalk C x) (irr : Irreducible π) :
    ∃ (U : C.left.Opens) (_ : IsAffineOpen U) (hx : pointSupport C x ∈ U) (t : Γ(C.left,U)),
      stollArcGerm C x U hx t = π ∧
      (letI := (Polynomial.aeval t : k[X] →ₐ[k] Γ(C.left,U)).toRingHom.toAlgebra
       Algebra.FinitePresentation k[X] Γ(C.left,U) ∧ ∃ r : Γ(C.left,U),
         stollResidue C x (stollArcGerm C x U hx r) ≠ 0 ∧ Algebra.Etale k[X] (Localization.Away r)) := by
  obtain ⟨W,hw,s,hs⟩ := C.left.presheaf.exists_germ_eq (x := pointSupport C x) π
  obtain ⟨_,⟨U : C.left.Opens,hU,rfl⟩,hx,sub⟩ :=
    C.left.isBasis_affineOpens.exists_subset_of_mem_open hw W.isOpen
  let t := C.left.presheaf.map (homOfLE (show U ≤ W from sub)).op s
  have ht : stollArcGerm C x U hx t = π :=
    (C.left.presheaf.germ_res_apply (homOfLE (show U ≤ W from sub)) _ hx s).trans hs
  refine ⟨U,hU,hx,t,ht,?_⟩
  let z : U := ⟨pointSupport C x,hx⟩
  let P := (hU.primeIdealOf z).asIdeal
  letI : Algebra Γ(C.left,U) (stollStalk C x) :=
    TopCat.Presheaf.algebra_section_stalk C.left.presheaf z
  letI : IsLocalization.AtPrime (stollStalk C x) P := hU.isLocalization_stalk z
  letI : IsDomain Γ(C.left,U) := Function.Injective.isDomain
    (stollArcGerm C x U hx).toRingHom (stollArcGermInjective C x U hx)
  letI : Algebra.Smooth k Γ(C.left,U) :=
    affineSmooth C hU (sectionAlgebra_fromSpec (A := C) U hU)
  letI : IsScalarTower k Γ(C.left,U) (stollStalk C x) :=
    IsScalarTower.of_algebraMap_eq fun a => ((stollArcGerm C x U hx).commutes a).symm
  obtain ⟨fp,r,hr,het⟩ := stollEtaleParameterRing (k := k) (R := stollStalk C x)
    P t (by
      change Irreducible (stollArcGerm C x U hx t)
      rw [ht]
      exact irr) (by
      intro y
      change ∃ c : k, stollArcGerm C x U hx t ∣ y - algebraMap k (stollStalk C x) c
      rw [ht]
      exact stollResidueParameter C x π irr y)
  refine ⟨fp,r,?_,het⟩
  have hu : IsUnit (stollArcGerm C x U hx r) :=
    IsLocalization.map_units (stollStalk C x) (⟨r,hr⟩ : P.primeCompl)
  exact (hu.map (stollResidue C x)).ne_zero

end Q484.Curve
