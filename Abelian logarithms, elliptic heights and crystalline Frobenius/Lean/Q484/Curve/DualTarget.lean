import Q484.Curve.DualFrame
import Q484.Curve.CurveDualSum

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local Q484.TangentBase Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
variable {F : Type} [Field F] (A : AbelianVariety F) {g : ℕ}
    (C : A.parameters (Fin g)) (good : A.goodParameters C)

set_option maxHeartbeats 1500000 in
include good in
theorem dual_coordinates_at_origin (hC : IsAffineOpen C.U)
    (U : A.variety.left.Opens) (hU : IsAffineOpen U) (he : pointSupport A.variety A.origin ∈ U)
    (t : Fin g → Γ(A.variety.left,U)) (P : DualPoint A.variety A.origin → Prop)
    (full : ∀ w : Fin g → F, ∃ q : DualPoint A.variety A.origin, P q ∧
      ∃ h : ⊤ ≤ q.val ⁻¹ᵁ U, ∀ j, (curveDualEval U q.val h (t j)).snd = w j)
    (w : Fin g → F) :
    ∃ q : DualPoint A.variety A.origin, P q ∧
      ∃ h : ⊤ ≤ q.val ⁻¹ᵁ C.U, ∀ j, (curveDualEval C.U q.val h (C.coord j)).snd = w j := by
  let v := (lieParameterEquiv A C good).symm w
  let q := tangentEquiv A.variety A.origin v
  have hr : Set.range q.val ⊆ C.U := by
    apply dual_open_range
    rw [q.property.1]
    rintro _ ⟨p,rfl⟩
    rw [show p = (⊥ : PrimeSpectrum F) from Subsingleton.elim _ _]
    exact C.he
  have h : ⊤ ≤ q.val ⁻¹ᵁ C.U := fun p _ => hr (Set.mem_range_self p)
  refine ⟨q,all_dual_points_of_coordinates A C good U hU he t P full q,h,?_⟩
  intro j
  refine (congrArg TrivSqZeroExt.snd (tangentPoint_section v C.U hC C.he h (C.coord j))).trans ?_
  exact congrFun ((lieParameterEquiv A C good).apply_symm_apply w) j

end
end Q484.Curve
