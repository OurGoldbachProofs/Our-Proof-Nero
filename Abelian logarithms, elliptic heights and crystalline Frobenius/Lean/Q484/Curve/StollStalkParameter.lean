import Q484.Curve.StollDerivationBound
import Q484.Curve.StollParameterNonzero
import Q484.Curve.StollBoundedDerivation
import Q484.Curve.StollDVRDerivation
import Q484.Curve.StollStalkFiniteType
import Q484.Curve.StollResidueParameter
import Q484.Curve.TranscendentalDerivation

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
attribute [local instance] Lie.localAlgebra
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

theorem stollDVRParameter {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra k R] [Algebra.EssFiniteType k R]
    (π : R) (irr : Irreducible π) (res : ∀ r : R, ∃ c : k, π ∣ r - algebraMap k R c) :
    ∃ D : Derivation k R R, D π = 1 := by
  let F := FractionRing R
  letI : Algebra.EssFiniteType R F := .of_isLocalization F (nonZeroDivisors R)
  letI : Algebra.EssFiniteType k F := .comp k R F
  have ht : Transcendental k (algebraMap R F π) := by
    intro h
    have surj : Function.Bijective (algebraMap k (algebraicClosure k F)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    obtain ⟨b,hb⟩ := surj.2 ⟨_,mem_algebraicClosure_iff.mpr h⟩
    exact stollIrreducibleNonconstant k F π irr
      ⟨b,congrArg (fun w : algebraicClosure k F => (w : F)) hb⟩
  obtain ⟨δ,hδ⟩ := transcendental_field_derivation ht
  have regular := stollBoundedDerivation π irr res δ hδ (stollDerivationBound R δ)
  obtain ⟨D,hD,_⟩ := stollDVRDerivation δ π (by rw [hδ]; exact one_ne_zero)
    (fun r => by simpa only [hδ,one_mul] using regular r)
  exact ⟨D,hD⟩

theorem stollStalkParameter (C : Over (Spec (.of k))) [IsIntegral C.left]
    [LocallyOfFiniteType C.hom] (x : fieldSource k ⟶ C)
    [IsDiscreteValuationRing (stollStalk C x)] (π : stollStalk C x) (irr : Irreducible π) :
    ∃ D : Derivation k (stollStalk C x) (stollStalk C x), D π = 1 := by
  letI := stollStalkFiniteType C x
  exact stollDVRParameter π irr (stollResidueParameter C x π irr)

end Q484.Curve
