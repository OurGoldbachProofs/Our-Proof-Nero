import Q484.Spread.Transfer
import Q484.Spread.Projection

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Spread
open Q484.Geometry

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {A : AbelianVariety F} {B : AbelianVariety K}
  {U : VectorExtension A} {V : VectorExtension B}
  (M : Model A.variety B.variety) (P : Model U.total V.total)
  (hm : M.respectsAdd) (hp : P.respectsAdd)
  (hK : V.projection.left ≫ M.proj = P.proj ≫ U.projection.left)
  (E : IntermediateField F K) {C : AbelianVariety E} {W : VectorExtension C}
  (N : Model A.variety C.variety) (Q : Model U.total W.total)
  (hn : N.respectsAdd) (hq : Q.respectsAdd)
  (hE : W.projection.left ≫ N.proj = Q.proj ≫ U.projection.left)

include hK hE in
theorem transfer_project (y : W.points) :
    V.project (fieldSource K) (P.transfer hp E Q hq y) =
      M.transfer hm E N hn (W.project (fieldSource E) y) := by
  apply Additive.toMul.injective
  apply M.ext
  rw [M.transfer_base]
  change ((P.transfer hp E Q hq y).toMul.left ≫ V.projection.left) ≫ M.proj =
    fieldSpecMap E K ≫ (y.toMul.left ≫ W.projection.left) ≫ N.proj
  rw [Category.assoc, hK, ← Category.assoc, P.transfer_base]
  simp only [Category.assoc, hE]

include hK hE hm hn in
theorem transfer_dense [IsAlgClosed K] (y : W.points)
    (hd : B.cyclicDense (V.project (fieldSource K) (P.transfer hp E Q hq y))) :
    DenseRange (fun n : ℤ =>
      pointSupport C.variety (n • W.project (fieldSource E) y).toMul) := by
  obtain ⟨R, hR⟩ := M.factor E N
  exact projected_dense_descent R.proj R.surj (M.transfer hm E N hn)
    (M.transfer_proj hm E N hn R hR) (P.transfer hp E Q hq)
    (transfer_project M P hm hp hK E N Q hn hq hE) y hd

include hK hm in
theorem finite_dense_marking [IsAlgClosed K] [Algebra.IsAlgebraic F K]
    (x : V.points) (hd : B.cyclicDense (V.project (fieldSource K) x))
    (D : IntermediateField F K) [FiniteDimensional F D] :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧ D ≤ E ∧
      ∀ {C : AbelianVariety E} {W : VectorExtension C}
        (N : Model A.variety C.variety) (Q : Model U.total W.total)
        (_ : N.respectsAdd) (hq : Q.respectsAdd),
        W.projection.left ≫ N.proj = Q.proj ≫ U.projection.left →
        ∃ y : W.points, P.transfer hp E Q hq y = x ∧
          DenseRange (fun n : ℤ =>
            pointSupport C.variety (n • W.project (fieldSource E) y).toMul) := by
  obtain ⟨E, he, hD, h⟩ := P.finite_group_marking hp (fun _ : Unit => x) D
  refine ⟨E, he, hD, ?_⟩
  intro C W N Q hn hq hE
  obtain ⟨y, hy⟩ := h Q hq
  refine ⟨y (), hy (), transfer_dense M P hm hp hK E N Q hn hq hE _ ?_⟩
  rw [hy]
  exact hd

end Q484.Spread
