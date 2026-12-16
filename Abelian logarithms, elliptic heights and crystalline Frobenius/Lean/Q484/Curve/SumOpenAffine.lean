import Q484.Curve.TraceCharts
import Q484.Geometry.AffineEval

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q484.Geometry Q484.Local Q484.TangentBase
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {g : ℕ} {A : AbelianVariety F}
    {Y : Over (Spec (.of F))} [IsIntegral Y.left] [IsIntegral A.variety.left]

private theorem sum_generic_mem {T : Scheme.{0}} (q : Y.left ⟶ T) [IsDominant q]
    (W : T.Opens) (hw : (W : Set T).Nonempty) : genericPoint Y.left ∈ q ⁻¹ᵁ W := by
  obtain ⟨y,hy⟩ := q.denseRange.exists_mem_open W.isOpen hw
  have hc : closure ({genericPoint Y.left} : Set Y.left) = Set.univ :=
    (IrreducibleSpace.isIrreducible_univ Y.left).closure_genericPoint isClosed_univ
  have hg : genericPoint Y.left ⤳ y :=
    specializes_iff_mem_closure.mpr (by
      rw [hc]
      trivial)
  exact hg.mem_open (q ⁻¹ᵁ W).isOpen hy

theorem sum_open [LocallyOfFiniteType Y.hom]
    (X : Over (Spec (.of F))) (U : X.left.Opens) [Nonempty U]
    (C : A.parameters (Fin g))
    (π : Fin g → (Y ⟶ X)) [∀ i, IsDominant (π i).left]
    (f : Y ⟶ A.variety) [IsDominant f.left] :
    ∃ V : Y.left.Opens, IsAffineOpen V ∧ Nonempty V ∧ IsDomain Γ(Y.left,V) ∧
      Algebra.FiniteType F Γ(Y.left,V) ∧ V ≤ f.left ⁻¹ᵁ C.U ∧ ∀ i, V ≤ (π i).left ⁻¹ᵁ U := by
  let W : Y.left.Opens := ⟨⋂ i, ((π i).left ⁻¹ᵁ U : Set Y.left),
    isOpen_iInter_of_finite fun i => ((π i).left ⁻¹ᵁ U).isOpen⟩
  obtain ⟨u⟩ := (inferInstance : Nonempty U)
  have hW : genericPoint Y.left ∈ W :=
    Set.mem_iInter.mpr fun i => sum_generic_mem (Y := Y) (π i).left U ⟨u.val,u.property⟩
  have hf : genericPoint Y.left ∈ f.left ⁻¹ᵁ C.U :=
    sum_generic_mem (Y := Y) f.left C.U ⟨_,C.he⟩
  obtain ⟨V,hV,hg,hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint Y.left ∈ (f.left ⁻¹ᵁ C.U) ⊓ W from ⟨hf,hW⟩)
  letI : Nonempty V := ⟨⟨_,hg⟩⟩
  have hle : V ≤ (f.left ⁻¹ᵁ C.U) ⊓ W := hsub
  refine ⟨V,hV,inferInstance,inferInstance,?_,hle.trans inf_le_left,?_⟩
  · have ft := Y.hom.finiteType_appLE (isAffineOpen_top _) hV (by simp)
    have hi : (Scheme.ΓSpecIso (.of F)).inv.hom.FiniteType := by
      apply RingHom.FiniteType.of_surjective
      intro a
      exact ⟨(Scheme.ΓSpecIso (.of F)).hom a,
        congrArg (fun r : Γ(Spec (.of F), ⊤) ⟶ Γ(Spec (.of F), ⊤) => r a)
          (Scheme.ΓSpecIso (.of F)).hom_inv_id⟩
    exact ft.comp hi
  · intro i y hy
    exact Set.mem_iInter.mp (show y ∈ W from (hle hy).2) i

end Q484.Curve
