import Q484.Curve.CurveDualPull
import Q484.Curve.DualFrame
import Q484.Local.DualTranslate

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local Q484.TangentBase Q484.Rank
open scoped CategoryTheory.MonObj

variable {F : Type} [Field F] {A : AbelianVariety F} {g : ℕ}

set_option maxHeartbeats 2200000 in
theorem translated_dual_surjective
    (C : A.parameters (Fin g)) (good : A.goodParameters C)
    (a : fieldSource F ⟶ A.variety) (ha : pointSupport A.variety a ∈ C.U)
    (P : DualPoint A.variety A.origin → Prop)
    (full : ∀ w : Fin g → F, ∃ q : DualPoint A.variety A.origin, P q ∧
      ∃ h : ⊤ ≤ (q.val ≫ ((𝟙 A.variety) *
        ((Over.homMk A.variety.hom (Category.comp_id _) : A.variety ⟶ fieldSource F) ≫ a)).left) ⁻¹ᵁ C.U,
        ∀ j, (curveDualEval C.U _ h (C.coord j)).snd = w j) :
    ∀ q, P q := by
  let b : A.variety ⟶ fieldSource F := Over.homMk A.variety.hom (Category.comp_id _)
  let τ := 𝟙 A.variety * (b ≫ a)
  have hb : A.origin ≫ b = 𝟙 _ := Over.OverMorphism.ext (Over.w A.origin)
  have ht : A.origin ≫ τ = a := by
    unfold τ
    rw [MonObj.comp_mul,Category.comp_id,← Category.assoc,hb,Category.id_comp]
    exact one_mul _
  have hm : pointSupport A.variety A.origin ∈ τ.left ⁻¹ᵁ C.U := by
    change (A.origin ≫ τ).left (⊥ : PrimeSpectrum F) ∈ C.U
    rw [ht]
    exact ha
  obtain ⟨U,hU,he,hle⟩ := exists_isAffineOpen_mem_and_subset hm
  apply all_dual_points_of_coordinates A C good U hU he
    (fun j => τ.left.appLE C.U U hle (C.coord j)) P
  intro w
  obtain ⟨q,hq,h,hv⟩ := full w
  have hr : Set.range q.val ⊆ U := by
    apply dual_open_range
    rw [q.property.1]
    rintro _ ⟨z,rfl⟩
    rw [show z = (⊥ : PrimeSpectrum F) from Subsingleton.elim _ _]
    exact he
  have hu : ⊤ ≤ q.val ⁻¹ᵁ U := fun z _ => hr (Set.mem_range_self z)
  refine ⟨q,hq,hu,?_⟩
  intro j
  exact (congrArg TrivSqZeroExt.snd
    (curveDualEval_pull τ.left C.U U hle q.val hu h (C.coord j))).trans (hv j)

end Q484.Curve
