import Q484.Curve.EtaleDifferential
import Q484.Curve.CurveDualEval
import Q484.Local.TangentGerm

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Spread Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] {d g : ℕ}

theorem curve_dual_sum (A : AbelianVariety F) (C : A.parameters (Fin d))
    (hu : IsAffineOpen C.U)
    (x : Fin g → schemePoints A.variety (dualFieldSource F))
    (hx : ∀ j, dualFieldZero F ≫ (x j).toMul = A.origin)
    (h : ∀ j, ⊤ ≤ (x j).toMul.left ⁻¹ᵁ C.U)
    (hs : ⊤ ≤ (∑ j, x j).toMul.left ⁻¹ᵁ C.U) (i : Fin d) :
    (curveDualEval C.U (∑ j, x j).toMul.left hs (C.coord i)).snd =
      ∑ j, (curveDualEval C.U (x j).toMul.left (h j) (C.coord i)).snd := by
  let t : lieSpace A.variety A.origin →+ schemePoints A.variety (dualFieldSource F) :=
    { toFun := fun z => Additive.ofMul (invariantTangent z)
      map_zero' := congrArg Additive.ofMul (Over.OverMorphism.ext (tangentPoint_zero_vector A) :
        invariantTangent (0 : lieSpace A.variety A.origin) = 1)
      map_add' := fun v w => congrArg Additive.ofMul (tangent_lift_add A v w) }
  have rep (j : Fin g) : ∃ v, t v = x j := by
    obtain ⟨v,hv⟩ := tangentPoint_exists (A := A.variety) (e := A.origin) (x j).toMul.left
      (congrArg (fun z : fieldSource F ⟶ A.variety => z.left) (hx j)) (Over.w (x j).toMul)
    exact ⟨v,congrArg Additive.ofMul (Over.OverMorphism.ext hv :
      invariantTangent v = (x j).toMul)⟩
  choose v hv using rep
  have ev (q : schemePoints A.variety (dualFieldSource F))
      (hq : ⊤ ≤ q.toMul.left ⁻¹ᵁ C.U) (w : lieSpace A.variety A.origin) (hw : t w = q) :
      (curveDualEval C.U q.toMul.left hq (C.coord i)).snd =
        Lie.eval A.variety A.origin w (C.germ i) := by
    subst q
    exact congrArg TrivSqZeroExt.snd (tangentPoint_section w C.U hu C.he hq (C.coord i))
  have he : t (∑ j, v j) = ∑ j, x j := by rw [map_sum]; simp_rw [hv]
  rw [ev _ hs _ he,map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => (ev _ (h j) _ (hv j)).symm

end
end Q484.Curve
