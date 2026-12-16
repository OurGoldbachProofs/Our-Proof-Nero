import Q484.Spread.Intermediate
import Q484.Geometry.FieldTopology

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.Spread.Model
open Q484.Geometry
noncomputable section

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))}
  [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
  (M : Model X Y) (hm : M.respectsAdd)

section
variable (E : IntermediateField F K) {Z : Over (Spec (.of E))}
  [GrpObj Z] [IsCommMonObj Z] (N : Model X Z) (hn : N.respectsAdd)

def transfer : schemePoints Z (fieldSource E) →+ schemePoints Y (fieldSource K) :=
  (M.pointAddEquiv hm).symm.toAddMonoidHom.comp
    ((restrictPoints X (fieldTowerArrow F E K)).comp (N.pointAddEquiv hn).toAddMonoidHom)

theorem transfer_base (y : schemePoints Z (fieldSource E)) :
    (M.transfer hm E N hn y).toMul.left ≫ M.proj =
      fieldSpecMap E K ≫ y.toMul.left ≫ N.proj :=
  M.up_proj (fieldTowerArrow F E K ≫ N.down y.toMul)

theorem transfer_proj (R : Model Z Y) (hR : R.proj ≫ N.proj = M.proj)
    (y : schemePoints Z (fieldSource E)) :
    (M.transfer hm E N hn y).toMul.left ≫ R.proj = fieldSpecMap E K ≫ y.toMul.left := by
  apply N.cartesian.hom_ext
  · rw [Category.assoc, hR, Category.assoc, M.transfer_base hm E N hn]
  · rw [Category.assoc, R.comm, ← Category.assoc, Over.w, Category.assoc, Over.w]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

end

theorem finite_group_marking [Algebra.IsAlgebraic F K] [LocallyOfFiniteType X.hom]
    {α : Type*} [Finite α] (x : α → schemePoints Y (fieldSource K))
    (D : IntermediateField F K) [FiniteDimensional F D] :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧ D ≤ E ∧
      ∀ {Z : Over (Spec (.of E))} [GrpObj Z] [IsCommMonObj Z]
        (N : Model X Z) (hn : N.respectsAdd),
        ∃ y : α → schemePoints Z (fieldSource E), ∀ i, M.transfer hm E N hn (y i) = x i := by
  obtain ⟨E, he, hD, h⟩ := M.finite_marking (fun i => (x i).toMul) D
  refine ⟨E, he, hD, ?_⟩
  intro Z _ _ N hn
  obtain ⟨R, y, hR, hy⟩ := h N
  refine ⟨fun i => Additive.ofMul (y i), fun i => ?_⟩
  apply Additive.toMul.injective
  apply R.ext
  exact (M.transfer_proj hm E N hn R hR _).trans (hy i).symm

end
end Q484.Spread.Model

