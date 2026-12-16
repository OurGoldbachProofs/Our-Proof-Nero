import Q484.Spread.Model

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.Spread
open Q484.Geometry
noncomputable section

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {A : AbelianVariety F} {B : AbelianVariety K}
  {E : VectorExtension A} {D : VectorExtension B}
  (M : Model A.variety B.variety) (N : Model E.total D.total)
  (hm : M.respectsAdd) (hn : N.respectsAdd)
  (square : D.projection.left ≫ M.proj = N.proj ≫ E.projection.left)

include square in
theorem extend_project (x : E.points) :
    D.project (fieldSource K) (N.extend hn x) =
      M.extend hm (E.project (fieldSource F) x) := by
  apply Additive.toMul.injective
  apply M.ext
  rw [M.extend_proj]
  change ((N.extend hn x).toMul.left ≫ D.projection.left) ≫ M.proj =
    fieldSpecMap F K ≫ x.toMul.left ≫ E.projection.left
  rw [Category.assoc, square, ← Category.assoc, N.extend_proj, Category.assoc]

include square hm in
theorem dense_model [IsAlgClosed K] (x : E.points)
    (hd : B.cyclicDense (D.project (fieldSource K) (N.extend hn x))) :
    DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource F) x).toMul) :=
  projected_dense_descent M.proj M.surj (M.extend hm) (M.extend_proj hm)
    (N.extend hn) (extend_project M N hm hn square) x hd

end
end Q484.Spread
