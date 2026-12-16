import Q484.HeightFull.SchemeModel
import Q484.HeightFull.StrictBase
import Q484.HeightFull.BaseBadSet
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IntermediateField IsLocalRing
variable {K Ω I J : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

inductive LocalPresentation (N : ℕ) (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (H : IntermediateField K Ω) (O : Type) [CommRing O] [Algebra O H] : Prop where
  | mk
    (X Y Z : Over (Spec (.of O))) [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
    (π : X ⟶ Z) (sections : ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ X.left, s ≫ π.left = U.ι)
    (torusO : (J → Additive Oˣ) →+ integralPoints X)
    (projO : integralPoints X →+ (I → integralPoints Y))
    (product : (I → integralPoints Y) ≃ (Over.mk (𝟙 (Spec (.of O))) ⟶ Z))
    (project : ∀ d, d.toMul ≫ π = product (projO d))
    (inj : Function.Injective torusO)
    (exactO : ∀ y, projO y = 0 ↔ ∃ z, torusO z = y)
    (j : integralPoints X →+ fieldRows G H) (k : integralPoints Y →+ fieldRows B H)
    (hk : Function.Injective k)
    (comm : ∀ y a, p (towerPoints K H Ω G (j y)) a = towerPoints K H Ω B (k (projO y a)))
    (toric : ∀ z, towerPoints K H Ω G (j (torusO z)) = i (fun s =>
      Additive.ofMul (Units.map ((algebraMap H Ω).comp (algebraMap O H)).toMonoidHom (z s).toMul)))
    (r : integralPoints X) (integral : restrictPoints G (fieldPointArrow K Ω) R =
      towerPoints K H Ω G (j r))
    [IsFinite (modelMultiply Y N).left] [Etale (modelMultiply Y N).left]
    (generic : fieldRows B Ω ≃+ schemePoints Y (Over.mk
      (Spec.map (CommRingCat.ofHom ((algebraMap H Ω).comp (algebraMap O H))))))
    (extension : ∀ u, generic (towerPoints K H Ω B (k u)) =
      restrictPoints Y (modelArrow ((algebraMap H Ω).comp (algebraMap O H))) u) :
    LocalPresentation N R i p H O

def HasModelsOutside (N : ℕ) (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω)) (T : Finset ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → l ∉ T → ¬ l ∣ N →
    ∀ v : Ideal (𝓞 K), v.IsMaximal → v.LiesOver (Ideal.span {(l : ℤ)}) →
    ∀ (H : IntermediateField K Ω) (O : Type) [CommRing O] [IsDomain O]
      [IsDiscreteValuationRing O] [HenselianLocalRing O]
      [IsAlgClosed (ResidueField O)] [CharP (ResidueField O) l]
      [Algebra O H] [IsFractionRing O H] (base : 𝓞 K →+* O),
      (∀ x : 𝓞 K, algebraMap O H (base x) = algebraMap K H (x : K)) →
      Ideal.map base v = maximalIdeal O → LocalPresentation G B N R i p H O

set_option maxHeartbeats 2400000 in
theorem good_fibre_of_models [IsAlgClosed Ω] (N : ℕ)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω)) (T : Finset ℕ)
    (models : HasModelsOutside G B N R i p T)
    (l : ℕ) (hl : l.Prime) (hT : l ∉ T) (hd : ¬ l ∣ N)
    (v : Ideal (𝓞 K)) [v.IsMaximal] [hv : v.LiesOver (Ideal.span {(l : ℤ)})]
    [Algebra.IsEtaleAt ℤ v] : GoodFibre G B N R i p l v := by
  obtain ⟨H,O,ring,domain,dvr,hensel,closed,char,alg,frac,base,compat,he⟩ :=
    strict_base K Ω l hl v
  cases models l hl hT hd v inferInstance hv H O base compat he with
  | mk X Y Z π sections torusO projO product project inj exactO j k hk comm toric r integral
      generic extension =>
    exact GoodFibre.of_models G B N R i p l hl v hv H base compat he X Y Z π sections
      torusO projO product project inj exactO j k hk comm toric r integral generic extension

end Q484.Height
