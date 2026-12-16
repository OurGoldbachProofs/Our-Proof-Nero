import Q484.Curve.FieldEndLog
import Q484.Curve.ModelMapEquivariant

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
set_option maxHeartbeats 2000000
variable {k F : Type} [Field k] [Field F] [Algebra k F]
  (A : AbelianVariety F) (B : AbelianVariety k)
  (iso : A.variety ≅ ambientBase B.variety F)

theorem fieldEndLift_id : fieldEndLift A B iso (𝟙 _) = 𝟙 _ := by
  rw [fieldEndLift,CategoryTheory.Functor.map_id]
  change iso.hom ≫ 𝟙 (ambientBase B.variety F) ≫ iso.inv = 𝟙 _
  rw [Category.id_comp,iso.hom_inv_id]

theorem fieldEndLift_comp (f g : B.variety ⟶ B.variety) :
    fieldEndLift A B iso (f ≫ g) = fieldEndLift A B iso f ≫ fieldEndLift A B iso g := by
  simp [fieldEndLift,Category.assoc]

private theorem fieldLift_ext [IsAlgClosed F] (f g : A.variety ⟶ A.variety)
    (h : ∀ x : A.points, x.toMul ≫ f = x.toMul ≫ g) : f = g := by
  have : AlgebraicGeometry.IsReduced A.variety.left := reduced_smooth_scheme A.variety.hom
  apply Over.OverMorphism.ext
  have hd : IsDominant (equalizer.ι f.left g.left) := by
    refine ⟨(denseRange_pointSupport A.variety).mono ?_⟩
    rintro _ ⟨y,rfl⟩
    have he : y.left ≫ f.left = y.left ≫ g.left :=
      congrArg (fun z : fieldSource F ⟶ A.variety => z.left) (h (Additive.ofMul y))
    refine ⟨equalizer.lift y.left he (⊥ : PrimeSpectrum F), ?_⟩
    exact congrArg (fun q : Spec (.of F) ⟶ A.variety.left =>
      q (⊥ : PrimeSpectrum F)) (equalizer.lift_ι y.left he)
  exact ext_of_isDominant_of_isSeparated A.variety.hom
    (by rw [Over.w f,Over.w g]) (equalizer.ι f.left g.left) (equalizer.condition _ _)

variable [IsMonHom iso.hom] [IsMonHom iso.inv]

theorem fieldEndLift_point (g : B.variety ⟶ B.variety) [IsMonHom g] (x : A.points) :
    modelPointEquiv A B iso (Additive.ofMul (x.toMul ≫ fieldEndLift A B iso g)) =
      Additive.ofMul ((modelPointEquiv A B iso x).toMul ≫ g) := by
  apply Additive.toMul.injective
  exact modelPointEquiv_natural A B iso A B iso (fieldEndLift A B iso g) g
    (by simp [fieldEndLift,Category.assoc]) x

variable [IsAlgClosed F]

theorem fieldEndLift_one : fieldEndLift A B iso 1 = 1 := by
  have : IsMonHom (1 : B.variety ⟶ B.variety) := by
    rw [CategoryTheory.Hom.one_def]
    infer_instance
  apply fieldLift_ext A
  intro x
  rw [MonObj.comp_one]
  apply Additive.ofMul.injective
  apply (modelPointEquiv A B iso).injective
  rw [fieldEndLift_point, MonObj.comp_one]
  exact (map_zero (modelPointEquiv A B iso)).symm

theorem fieldEndLift_mul (f g : B.variety ⟶ B.variety) [IsMonHom f] [IsMonHom g] :
    fieldEndLift A B iso (f*g) = fieldEndLift A B iso f * fieldEndLift A B iso g := by
  have : IsMonHom (f*g) := by
    rw [CategoryTheory.Hom.mul_def]
    infer_instance
  apply fieldLift_ext A
  intro x
  rw [MonObj.comp_mul]
  apply Additive.ofMul.injective
  apply (modelPointEquiv A B iso).injective
  change _ = modelPointEquiv A B iso (Additive.ofMul (x.toMul ≫ fieldEndLift A B iso f) +
    Additive.ofMul (x.toMul ≫ fieldEndLift A B iso g))
  rw [map_add,fieldEndLift_point,fieldEndLift_point,fieldEndLift_point,MonObj.comp_mul]
  rfl

end
end Q484.Curve
