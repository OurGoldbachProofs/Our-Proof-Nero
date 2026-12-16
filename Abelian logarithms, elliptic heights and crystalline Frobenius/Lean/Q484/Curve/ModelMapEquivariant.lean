import Q484.Curve.MixedModel
import Q484.Curve.MultiFactorAxes

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F]
  (A : AbelianVariety F) (B : AbelianVariety k)
  (e : A.variety ≅ ambientBase B.variety F) [IsMonHom e.hom]

variable (A' : AbelianVariety F) (B' : AbelianVariety k)
  (e' : A'.variety ≅ ambientBase B'.variety F) [IsMonHom e'.hom]

variable (f : A.variety ⟶ A'.variety) [IsMonHom f]
    (g : B.variety ⟶ B'.variety)
    (sq : f ≫ e'.hom = e.hom ≫ (Over.pullback (fieldSpecMap k F)).map g)

include sq in
set_option maxHeartbeats 1200000 in
theorem modelPointEquiv_natural (x : A.points) :
    (modelPointEquiv A' B' e' (geomPointHom A A' f x)).toMul =
      (modelPointEquiv A B e x).toMul ≫ g := by
  change ambientForgetPoint ((x.toMul ≫ f) ≫ e'.hom) =
    ambientForgetPoint (x.toMul ≫ e.hom) ≫ g
  rw [Category.assoc, sq, ← Category.assoc]
  apply Over.OverMorphism.ext
  change ((x.toMul ≫ e.hom).left ≫ ((Over.pullback (fieldSpecMap k F)).map g).left) ≫
    pullback.fst _ _ = ((x.toMul ≫ e.hom).left ≫ pullback.fst _ _) ≫ g.left
  rw [Category.assoc, show ((Over.pullback (fieldSpecMap k F)).map g).left ≫
    pullback.fst B'.variety.hom (fieldSpecMap k F) =
    pullback.fst B.variety.hom (fieldSpecMap k F) ≫ g.left from pullback.lift_fst _ _ _,
    Category.assoc]

include sq in
set_option maxHeartbeats 1200000 in
theorem modelMap_equivariant (σ : F ≃ₐ[k] F) (x : A.points) :
    letI := modelAction A B e
    letI := modelAction A' B' e'
    geomPointHom A A' f (σ • x) = σ • geomPointHom A A' f x := by
  letI := modelAction A B e
  letI := modelAction A' B' e'
  apply (modelPointEquiv A' B' e').injective
  rw [modelPointEquiv_smul A' B' e']
  apply Additive.toMul.injective
  rw [modelPointEquiv_natural A B e A' B' e' f g sq, modelPointEquiv_smul A B e]
  change (galoisArrow σ ≫ (modelPointEquiv A B e x).toMul) ≫ g =
    galoisArrow σ ≫ (modelPointEquiv A' B' e' (geomPointHom A A' f x)).toMul
  rw [modelPointEquiv_natural A B e A' B' e' f g sq, Category.assoc]

end
end Q484.Curve
