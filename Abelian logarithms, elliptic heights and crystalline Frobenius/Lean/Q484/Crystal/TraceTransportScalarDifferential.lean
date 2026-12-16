import Q484.Crystal.TraceTransportScalarSquare

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R : Type u} (S : Type u) {B C : Type u} [CommRing R] [CommRing S]
  [CommRing B] [CommRing C] [Algebra R S] [Algebra R B] [Algebra R C]
  [Algebra S C] [IsScalarTower R S C] (f : B →ₐ[R] C)

noncomputable def traceScalarDifferentialOfMap : Ω[B⁄R] →ₛₗ[algebraMap R S] Ω[C⁄S] := by
  letI : Algebra B C := f.toRingHom.toAlgebra
  letI : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  exact traceScalarDifferential R S B C

theorem traceScalarDifferentialOfMap_smul (a : B) (ω : Ω[B⁄R]) :
    traceScalarDifferentialOfMap S f (a • ω) = f a • traceScalarDifferentialOfMap S f ω := by
  letI : Algebra B C := f.toRingHom.toAlgebra
  letI : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  change KaehlerDifferential.map R S B C (a • ω) =
    algebraMap B C a • KaehlerDifferential.map R S B C ω
  rw [map_smul, algebraMap_smul]

theorem traceScalarDifferentialOfMap_D (x : B) :
    traceScalarDifferentialOfMap S f (D R B x) = D S C (f x) := by
  letI : Algebra B C := f.toRingHom.toAlgebra
  letI : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  exact KaehlerDifferential.map_D R S B C x

end Q484.Crystal
