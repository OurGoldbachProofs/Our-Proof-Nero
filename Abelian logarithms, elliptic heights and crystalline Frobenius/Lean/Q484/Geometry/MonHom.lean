import Q484.Geometry.Points

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open SemiCartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Q484.Geometry

theorem isMonHom_of_additive {K : Type*} [Field K]
    {X Y : Over (Spec (.of K))} [GrpObj X] [GrpObj Y] (f : X ⟶ Y)
    (h : ∀ T (x y : schemePoints X T), (x + y).toMul ≫ f =
      (Additive.ofMul (x.toMul ≫ f) + Additive.ofMul (y.toMul ≫ f)).toMul) :
    IsMonHom f := by
  have hm (T) (x y : T ⟶ X) : (x * y) ≫ f = (x ≫ f) * (y ≫ f) :=
    h T (Additive.ofMul x) (Additive.ofMul y)
  constructor
  · have hz := hm (𝟙_ (Over (Spec (.of K)))) 1 1
    rw [one_mul] at hz
    have hu : (1 : 𝟙_ (Over (Spec (.of K))) ⟶ X) ≫ f = 1 :=
      mul_left_cancel (hz.symm.trans (mul_one _).symm)
    simpa only [CategoryTheory.Hom.one_def, toUnit_unique (toUnit _) (𝟙 _),
      Category.id_comp] using hu
  · have hp := hm _ (fst X X) (snd X X)
    rw [CategoryTheory.Hom.mul_def, lift_fst_snd, Category.id_comp,
      CategoryTheory.Hom.mul_def] at hp
    refine hp.trans ?_
    congr 1

end Q484.Geometry
