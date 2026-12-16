import Q484.HeightFull.StrictOrbit
import Q484.HeightFull.HenselChar
import Q484.HeightFull.LocalFrames
import Q484.HeightFull.EtaleFibres
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IsLocalRing
variable {K Ω I J : Type} [Field K] [Field Ω] [Algebra K Ω]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

theorem IntegralModelAt.of_etale [IsSepClosed Ω] (N : ℕ) (q : fieldRows G Ω)
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω)) (H : IntermediateField K Ω)
    {O D A : Type} [CommRing O] [HenselianLocalRing O] [IsSepClosed (ResidueField O)]
    [AddCommGroup D] [AddCommGroup A] (map : O →+* H) (inj : Function.Injective map)
    {l : ℕ} [CharP (ResidueField O) l] (prime : ¬ l ∣ N)
    (torusO : (J → Additive Oˣ) →+ D) (projO : D →+ (I → A)) 
    (frames : ∀ a, ∃ L : J → ModuleCat.{0} O, (∀ s, Module.Invertible O (L s)) ∧
      Nonempty ((∀ s, O ≃ₗ[O] L s) ≃ {d // projO d = a}))
    (exactO : ∀ y, projO y = 0 ↔ ∃ z, torusO z = y)
    (j : D →+ fieldRows G H) (k : A →+ fieldRows B H) (hk : Function.Injective k)
    (comm : ∀ y a, p (towerPoints K H Ω G (j y)) a = towerPoints K H Ω B (k (projO y a)))
    (toric : ∀ z, towerPoints K H Ω G (j (torusO z)) = i (fun s =>
      Additive.ofMul (Units.map ((algebraMap H Ω).comp map).toMonoidHom (z s).toMul)))
    (R : D) (integral : N • q = towerPoints K H Ω G (j R))
    (fibres : EtaleFibres ((algebraMap H Ω).comp map) N ((towerPoints K H Ω B).comp k)) :
    IntegralModelAt G B N q i p H := by
  exact .mk map inj (residue_prime_to_isUnit prime) torusO projO
    (split_torus_projection_surjective (O := O) (J := J) projO frames) exactO j k hk
    comm toric R integral fibres.descend

end Q484.Height
