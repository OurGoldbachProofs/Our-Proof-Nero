import Q484.Spread.GroupExtension
import Q484.Spread.Marking

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Spread
open Q484.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
  {A : AbelianVariety F} (U : VectorExtension A)

theorem baseChange_projection (L : Type) [Field L] [Algebra F L]
    [Algebra.IsAlgebraic F L] :
    (baseChangeExtension L U).projection.left ≫ (baseChangeModel L A.variety).proj =
      (baseChangeModel L U.total).proj ≫ U.projection.left := by
  change ((Over.pullback (fieldSpecMap F L)).map U.projection).left ≫
      𝟙 _ ≫ pullback.fst _ _ = (𝟙 _ ≫ pullback.fst _ _) ≫ U.projection.left
  rw [Category.id_comp, Category.id_comp]
  exact (baseChangeSquare (fieldSpecMap F L) U.projection).w

def markingExtension (E : IntermediateField F K) :
    (baseChangeExtension E U).points →+ (baseChangeExtension K U).points :=
  (baseChangeModel K U.total).transfer (baseChange_respectsAdd K U.total) E
    (baseChangeModel E U.total) (baseChange_respectsAdd E U.total)

/-- The marked lift and its dense projection descend simultaneously to a
finite extension containing any prescribed finite starting field. -/
theorem finite_marked_extension [IsAlgClosed K]
    (x : (baseChangeExtension K U).points)
    (hd : (baseChangeAbelian K A).cyclicDense
      ((baseChangeExtension K U).project (fieldSource K) x))
    (D : IntermediateField F K) [FiniteDimensional F D] :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧ D ≤ E ∧
      ∃ y : (baseChangeExtension E U).points, markingExtension U E y = x ∧
        DenseRange (fun n : ℤ => pointSupport (baseChangeAbelian E A).variety
          (n • (baseChangeExtension E U).project (fieldSource E) y).toMul) := by
  obtain ⟨E, he, hD, h⟩ := finite_dense_marking (A := A) (U := U)
    (B := baseChangeAbelian K A) (V := baseChangeExtension K U)
    (baseChangeModel K A.variety) (baseChangeModel K U.total)
    (baseChange_respectsAdd K A.variety) (baseChange_respectsAdd K U.total)
    (baseChange_projection U K) x hd D
  exact ⟨E, he, hD, h (C := baseChangeAbelian E A) (W := baseChangeExtension E U)
    (baseChangeModel E A.variety) (baseChangeModel E U.total)
    (baseChange_respectsAdd E A.variety) (baseChange_respectsAdd E U.total)
    (baseChange_projection U E)⟩

end
end Q484.Spread
