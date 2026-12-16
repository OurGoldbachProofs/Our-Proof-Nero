import Q484.HeightFull.IntegralProduct
import Q484.HeightFull.LocalPresentation
import Q484.HeightFull.TorusModel
import Q484.HeightFull.SeparatedModel

open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IntermediateField IsLocalRing
variable {K Ω I J : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

set_option maxHeartbeats 3000000 in
theorem LocalPresentation.from_kernel (N : ℕ) (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (H : IntermediateField K Ω) {O : Type} [CommRing O] [IsDomain O]
    [Algebra O H] [IsFractionRing O H]
    (X Y Z T : Over (Spec (.of O))) [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
    [GrpObj Z] [IsCommMonObj Z] [IsSeparated Y.hom]
    (π : X ⟶ Z) [IsMonHom π] (pr : I → (Z ⟶ Y)) [∀ s, IsMonHom (pr s)]
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
    (sections : ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ X.left, s ≫ π.left = U.ι)
    (incl : T ⟶ X) (t : T ⟶ Over.mk (𝟙 (Spec (.of O))))
    (sq : IsPullback incl t π 1)
    (torusO : (J → Additive Oˣ) →+ integralPoints X)
    (units : (J → Additive Oˣ) ≃ (Over.mk (𝟙 (Spec (.of O))) ⟶ T))
    (tor : ∀ z, (torusO z).toMul = units z ≫ incl)
    (j : integralPoints X →+ fieldRows G H) (k : integralPoints Y →+ fieldRows B H)
    (comm : ∀ y a, p (towerPoints K H Ω G (j y)) a = towerPoints K H Ω B (k (integralProjection π pr y a)))
    (toric : ∀ z, towerPoints K H Ω G (j (torusO z)) = i (fun s =>
      Additive.ofMul (Units.map ((algebraMap H Ω).comp (algebraMap O H)).toMonoidHom (z s).toMul)))
    (r : integralPoints X) (integral : restrictPoints G (fieldPointArrow K Ω) R =
      towerPoints K H Ω G (j r))
    [IsFinite (modelMultiply Y N).left] [Etale (modelMultiply Y N).left]
    (generic : fieldRows B Ω ≃+ schemePoints Y (Over.mk
      (Spec.map (CommRingCat.ofHom ((algebraMap H Ω).comp (algebraMap O H))))))
    (extension : ∀ u, generic (towerPoints K H Ω B (k u)) =
      restrictPoints Y (modelArrow ((algebraMap H Ω).comp (algebraMap O H))) u) :
    LocalPresentation G B N R i p H O := by
  have kernel : IsPullback incl t π (integralProduct pr fan 0) := by
    rw [integralProduct_zero pr fan]
    exact sq
  obtain ⟨inj,exactO⟩ := torus_model_kernel π incl t torusO (integralProjection π pr)
    Additive.toMul (integralProduct pr fan) units (integralProjection_eq π pr fan) tor kernel
  have hk : Function.Injective k := by
    intro a b hab
    apply separated_model_injective Y ((algebraMap H Ω).comp (algebraMap O H))
      ((algebraMap H Ω).injective.comp (IsFractionRing.injective O H))
    rw [← extension,← extension,hab]
  exact .mk X Y Z π sections torusO (integralProjection π pr) (integralProduct pr fan)
    (integralProjection_eq π pr fan) inj exactO j k hk comm toric r integral generic extension

end Q484.Height

