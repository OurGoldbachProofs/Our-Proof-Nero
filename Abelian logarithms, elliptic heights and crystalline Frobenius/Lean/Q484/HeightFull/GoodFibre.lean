import Q484.HeightFull.EtaleModel
import Q484.HeightFull.LocalUnramified

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IntermediateField IsLocalRing
variable {K Ω I J : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

inductive GoodFibre (N : ℕ) (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω)) (l : ℕ) (v : Ideal (𝓞 K)) : Prop where
  | mk (H : IntermediateField K Ω)
    {O D A : Type} [CommRing O] [IsDomain O] [HenselianLocalRing O]
    [IsSepClosed (ResidueField O)] [CharP (ResidueField O) l]
    [IsIntegrallyClosed O] [Algebra O H] [IsFractionRing O H]
    [AddCommGroup D] [AddCommGroup A]
    (base : 𝓞 K →+* O) (compat : ∀ x : 𝓞 K, algebraMap O H (base x) = algebraMap K H x)
    (place : v = Ideal.comap base (maximalIdeal O))
    (uniformizer : ∃ x ∈ v, base x ∉ maximalIdeal O ^ 2)
    (torusO : (J → Additive Oˣ) →+ D) (projO : D →+ (I → A)) 
    (frames : ∀ a, ∃ L : J → ModuleCat.{0} O, (∀ s, Module.Invertible O (L s)) ∧
      Nonempty ((∀ s, O ≃ₗ[O] L s) ≃ {d // projO d = a}))
    (exactO : ∀ y, projO y = 0 ↔ ∃ z, torusO z = y)
    (j : D →+ fieldRows G H) (k : A →+ fieldRows B H) (hk : Function.Injective k)
    (comm : ∀ y a, p (towerPoints K H Ω G (j y)) a = towerPoints K H Ω B (k (projO y a)))
    (toric : ∀ z, towerPoints K H Ω G (j (torusO z)) = i (fun s =>
      Additive.ofMul (Units.map ((algebraMap H Ω).comp (algebraMap O H)).toMonoidHom (z s).toMul)))
    (r : D) (integral : restrictPoints G (fieldPointArrow K Ω) R = towerPoints K H Ω G (j r))
    (fibres : EtaleFibres ((algebraMap H Ω).comp (algebraMap O H)) N ((towerPoints K H Ω B).comp k)) :
    GoodFibre N R i p l v

theorem good_local_models [IsSepClosed Ω] (N : ℕ)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω)) (S : Finset ℕ)
    (good : ∀ l : ℕ, l.Prime → l ∉ S → ¬ l ∣ N →
      ∀ v : Ideal (𝓞 K), v.IsMaximal → v.LiesOver (Ideal.span {(l : ℤ)}) →
      GoodFibre G B N R i p l v)
    (q : fieldRows G Ω) (hq : N • q = restrictPoints G (fieldPointArrow K Ω) R) :
    LocalModels G B N q i p S := by
  intro l hl hs hd v hv hvp
  cases good l hl hs hd v hv hvp with
  | @mk H O D A _ _ _ _ _ _ _ _ _ _ base compat place uniformizer torusO projO frames
      exactO j k hk comm toric r integral fibres =>
    refine ⟨H,?_,O,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,base,compat,place,uniformizer⟩
    exact IntegralModelAt.of_etale G B N q i p H (algebraMap O H) (IsFractionRing.injective O H)
      hd torusO projO frames exactO j k hk comm toric r (hq.trans integral) fibres

end Q484.Height
