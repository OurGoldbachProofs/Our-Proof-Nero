import Q484.HeightFull.IntegralOrbit
import Q484.HeightFull.HenselUnits

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IsLocalRing
variable {K Ω I J : Type} [Field K] [Field Ω] [Algebra K Ω]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

theorem tower_fixes_rows (H : IntermediateField K Ω) (τ : Ω ≃ₐ[K] Ω)
    (fix : ∀ z : H, τ (z : Ω) = z) (x : fieldRows G H) :
    τ • towerPoints K H Ω G x = towerPoints K H Ω G x := by
  have ha : galoisArrow τ ≫ towerArrow K H Ω = towerArrow K H Ω := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap H Ω)) = Spec.map (CommRingCat.ofHom (algebraMap H Ω))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext z
    exact fix z
  change Additive.ofMul (galoisArrow τ ≫ towerArrow K H Ω ≫ x.toMul) =
    Additive.ofMul (towerArrow K H Ω ≫ x.toMul)
  rw [← Category.assoc,ha]

/-- The field H can be the maximal unramified extension at a chosen place.
The last clause concerns only the abelian quotient. -/
inductive IntegralModelAt (N : ℕ) (q : fieldRows G Ω)
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω)) (H : IntermediateField K Ω) : Prop where
  | mk {O D A : Type} [CommRing O] [HenselianLocalRing O] [IsSepClosed (ResidueField O)]
    [AddCommGroup D] [AddCommGroup A] (map : O →+* H) (inj : Function.Injective map)
    (unit : IsUnit (N : O))
    (torusO : (J → Additive Oˣ) →+ D) (projO : D →+ (I → A)) (onto : Function.Surjective projO)
    (exactO : ∀ y, projO y = 0 ↔ ∃ z, torusO z = y)
    (j : D →+ fieldRows G H) (k : A →+ fieldRows B H) (hk : Function.Injective k)
    (comm : ∀ y a, p (towerPoints K H Ω G (j y)) a = towerPoints K H Ω B (k (projO y a)))
    (toric : ∀ z, towerPoints K H Ω G (j (torusO z)) = i (fun s =>
      Additive.ofMul (Units.map ((algebraMap H Ω).comp map).toMonoidHom (z s).toMul)))
    (R : D) (integral : N • q = towerPoints K H Ω G (j R))
    (abel : ∀ a : A, ∀ y, N • y = towerPoints K H Ω B (k a) →
      ∃ b, towerPoints K H Ω B (k b) = y) :
    IntegralModelAt N q i p H

set_option maxHeartbeats 2100000 in
theorem integral_model_fixes (N : ℕ) (q : fieldRows G Ω)
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (hi : Function.Injective i) (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (H : IntermediateField K Ω) (model : IntegralModelAt G B N q i p H)
    (τ : Ω ≃ₐ[K] Ω) (fix : ∀ z : H, τ (z : Ω) = z) :
    (∀ y : fieldRows G Ω, N • y = N • q → τ • y = y) ∧
    (∀ y : fieldRows B Ω, N • y = 0 → τ • y = y) := by
  cases model with
  | @mk O D A _ _ _ _ _ map inj unit torusO projO onto exactO j k hk comm toric R integral abel =>
    let incl := (algebraMap H Ω).comp map
    have hinj : Function.Injective incl := (algebraMap H Ω).injective.comp inj
    refine integral_orbit_fixed G B N q i p hi hex τ incl (hensel_unit_root unit)
      ?_ torusO projO onto exactO ((towerPoints K H Ω G).comp j) ((towerPoints K H Ω B).comp k)
      ((towerPoints_injective K H Ω B).comp hk) comm toric R integral abel
      (fun z => tower_fixes_rows G H τ fix (j z)) (fun z => tower_fixes_rows B H τ fix (k z))
    intro u hu
    obtain ⟨v,_,hv⟩ := hensel_root_of_unity unit incl hinj u.val (congrArg Units.val hu)
    exact ⟨v,Units.ext hv⟩

end Q484.Height
