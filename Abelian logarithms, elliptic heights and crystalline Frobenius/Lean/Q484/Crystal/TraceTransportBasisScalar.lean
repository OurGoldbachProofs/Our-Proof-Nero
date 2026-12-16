import Q484.Crystal.TraceTransportBasisCech
import Q484.Crystal.TraceTransportRealizedMaps
import Q484.Crystal.TraceTransportScalarDifferential

namespace Q484.Crystal
open KaehlerDifferential
universe u
set_option maxHeartbeats 1800000
variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
  {B C T B' C' T' : Type u}
  [CommRing B] [CommRing C] [CommRing T] [CommRing B'] [CommRing C'] [CommRing T']
  [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R B'] [Algebra R C'] [Algebra R T']
  [Algebra R' B'] [Algebra R' C'] [Algebra R' T']
  [IsScalarTower R R' B'] [IsScalarTower R R' C'] [IsScalarTower R R' T']
  [Algebra B T] [Algebra C T] [Algebra B' T'] [Algebra C' T']
  [IsScalarTower R B T] [IsScalarTower R C T]
  [IsScalarTower R' B' T'] [IsScalarTower R' C' T']
  (P : TraceCechBasis R B C T) (Q : TraceCechBasis R' B' C' T')

theorem trace_basis_forms_equiv (p : R × R) :
    curveCechForms R B C T (P.equiv p) =
      Submodule.Quotient.mk (p := cechBoundaries (kahlerTotalD R B C T) _
        (kahlerTotalSquare R B C T)) (P.vector p) := by
  exact (curveCechForms R B C T).apply_symm_apply (Submodule.Quotient.mk (P.vector p))

theorem trace_basis_scalar
    [Algebra B B'] [Algebra C C'] [Algebra T T']
    [IsScalarTower R B B'] [IsScalarTower R C C'] [IsScalarTower R T T']
    (l : ∀ x, algebraMap T T' (algebraMap B T x) = algebraMap B' T' (algebraMap B B' x))
    (r : ∀ y, algebraMap T T' (algebraMap C T y) = algebraMap C' T' (algebraMap C C' y))
    (hω : traceScalarOne R R' B C T B' C' T' P.ω.val = Q.ω.val)
    (hη : traceScalarOne R R' B C T B' C' T' P.η.val = Q.η.val)
    (p : R × R) :
    traceScalarHomology R R' B C T B' C' T' l r (P.equiv p) =
      Q.equiv (algebraMap R R' p.1,algebraMap R R' p.2) := by
  have h₁ : traceScalarCycles R R' B C T B' C' T' l r P.ω = Q.ω := Subtype.ext hω
  have h₂ : traceScalarCycles R R' B C T B' C' T' l r P.η = Q.η := Subtype.ext hη
  apply (curveCechForms R' B' C' T').injective
  simp only [traceScalarHomology, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,trace_basis_forms_equiv]
  change Submodule.Quotient.mk (p := cechBoundaries (kahlerTotalD R' B' C' T') _
      (kahlerTotalSquare R' B' C' T'))
      (traceScalarCycles R R' B C T B' C' T' l r (p.1 • P.ω + p.2 • P.η)) =
    Submodule.Quotient.mk (algebraMap R R' p.1 • Q.ω + algebraMap R R' p.2 • Q.η)
  rw [map_add, map_smulₛₗ, map_smulₛₗ, h₁, h₂]

noncomputable def traceScalarOneOfMaps (S : Type u) [CommRing S] [Algebra R S]
    [Algebra S B'] [Algebra S C'] [Algebra S T']
    [IsScalarTower R S B'] [IsScalarTower R S C'] [IsScalarTower R S T']
    (fU : B →ₐ[R] B') (fV : C →ₐ[R] C') (fT : T →ₐ[R] T')
    (w : (Ω[B⁄R] × Ω[C⁄R]) × T) : (Ω[B'⁄S] × Ω[C'⁄S]) × T' :=
  ((traceScalarDifferentialOfMap S fU w.1.1, traceScalarDifferentialOfMap S fV w.1.2),
    fT w.2)

theorem trace_basis_scalar_maps
    (fU : B →ₐ[R] B') (fV : C →ₐ[R] C') (fT : T →ₐ[R] T')
    (fu : ∀ x, fT (algebraMap B T x) = algebraMap B' T' (fU x))
    (fv : ∀ x, fT (algebraMap C T x) = algebraMap C' T' (fV x))
    (hω : traceScalarOneOfMaps R' fU fV fT P.ω.val = Q.ω.val)
    (hη : traceScalarOneOfMaps R' fU fV fT P.η.val = Q.η.val)
    (p : R × R) :
    traceScalarHomologyOfMaps R' fU fV fT fu fv (P.equiv p) =
      Q.equiv (algebraMap R R' p.1,algebraMap R R' p.2) := by
  letI : Algebra B B' := fU.toRingHom.toAlgebra
  letI : IsScalarTower R B B' := IsScalarTower.of_algebraMap_eq fun r => (fU.commutes r).symm
  letI : Algebra C C' := fV.toRingHom.toAlgebra
  letI : IsScalarTower R C C' := IsScalarTower.of_algebraMap_eq fun r => (fV.commutes r).symm
  letI : Algebra T T' := fT.toRingHom.toAlgebra
  letI : IsScalarTower R T T' := IsScalarTower.of_algebraMap_eq fun r => (fT.commutes r).symm
  exact trace_basis_scalar P Q fu fv hω hη p

end Q484.Crystal
