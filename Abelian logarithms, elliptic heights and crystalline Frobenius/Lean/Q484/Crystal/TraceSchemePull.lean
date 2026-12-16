import Mathlib

open CategoryTheory AlgebraicGeometry

namespace Q484.Crystal
noncomputable section
universe u
variable {B R T : Type u} [CommRing B] [CommRing R] [CommRing T]
  [Algebra B R] [Algebra B T]
  (π : Spec (.of R) ⟶ Spec (.of T))
  (hπ : π ≫ Spec.map (CommRingCat.ofHom (algebraMap B T)) =
    Spec.map (CommRingCat.ofHom (algebraMap B R)))

def traceSchemePull : T →ₐ[B] R where
  toRingHom := (Spec.preimage π).hom
  commutes' b := by
    have e : CommRingCat.ofHom (algebraMap B T) ≫ Spec.preimage π =
        CommRingCat.ofHom (algebraMap B R) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage]
      exact hπ
    exact ConcreteCategory.congr_hom e b

theorem traceSchemePull_spec :
    Spec.map (CommRingCat.ofHom (traceSchemePull π hπ).toRingHom) = π :=
  Spec.map_preimage π

theorem traceSchemePull_point {S : Type u} [CommRing S] [Algebra B S] (x : R →ₐ[B] S) :
    Spec.map (CommRingCat.ofHom x.toRingHom) ≫ π =
      Spec.map (CommRingCat.ofHom (x.comp (traceSchemePull π hπ)).toRingHom) := by
  change _ = Spec.map (Spec.preimage π ≫ CommRingCat.ofHom x.toRingHom)
  rw [Spec.map_comp, Spec.map_preimage]

theorem traceSchemePull_field {L : Type u} [Field L] [Algebra B L]
    (x : R →ₐ[B] L) (y : T →ₐ[B] L)
    (hy : Spec.map (CommRingCat.ofHom x.toRingHom) ≫ π =
      Spec.map (CommRingCat.ofHom y.toRingHom)) :
    ∀ t, y t = x (traceSchemePull π hπ t) := by
  rw [traceSchemePull_point π hπ x] at hy
  intro t
  exact ConcreteCategory.congr_hom (Spec.map_injective hy.symm) t

theorem traceSchemePull_chart {X Y : Scheme.{u}}
    (f : X ⟶ Y) (i : Spec (.of R) ⟶ X) (j : Spec (.of T) ⟶ Y) [Mono j]
    (comm : i ≫ f = π ≫ j)
    {L : Type u} [Field L] [Algebra B L] (x : R →ₐ[B] L) (y : T →ₐ[B] L)
    (hy : Spec.map (CommRingCat.ofHom x.toRingHom) ≫ i ≫ f =
      Spec.map (CommRingCat.ofHom y.toRingHom) ≫ j) :
    ∀ t, y t = x (traceSchemePull π hπ t) := by
  apply traceSchemePull_field π hπ x y
  apply (cancel_mono j).mp
  rw [Category.assoc, ← comm]
  exact hy

end
end Q484.Crystal
