import Q484.Curve.DominantDualPoint
import Q484.Curve.TranslatedDualSurj
import Q484.Curve.DominantDualFrame
import Q484.Curve.DualPointLift

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.TangentBase
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {X : Over (Spec (.of F))} {A : AbelianVariety F}
    [IsIntegral X.left] [IsIntegral A.variety.left]

set_option maxHeartbeats 1500000 in
theorem dominant_dual_surjective (p : ℕ) [Fact p.Prime]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [Algebra F L] {g : ℕ}
    (C : A.parameters (Fin g)) (good : A.goodParameters C)
    (f : X ⟶ A.variety) [IsDominant f.left]
    (U : X.left.Opens) (hU : IsAffineOpen U) [Nonempty U] [IsDomain Γ(X.left,U)]
    [Algebra.FiniteType F Γ(X.left,U)] (h : U ≤ f.left ⁻¹ᵁ C.U) :
    ∃ x : fieldSource F ⟶ X, pointSupport X x ∈ U ∧
    ∀ q : DualPoint A.variety A.origin, ∃ y : dualFieldSource F ⟶ X,
      dualFieldZero F ≫ y = x ∧
      ((y ≫ f) * ((Over.homMk (dualProjection F) (Category.comp_id _) :
        dualFieldSource F ⟶ fieldSource F) ≫ (x ≫ f))⁻¹).left = q.val := by
  obtain ⟨x,hx,full⟩ := dominant_dual_point p L C good f U hU h
  let a := x ≫ f
  let b : A.variety ⟶ fieldSource F := Over.homMk A.variety.hom (Category.comp_id _)
  let π : dualFieldSource F ⟶ fieldSource F := Over.homMk (dualProjection F) (Category.comp_id _)
  let τ := 𝟙 A.variety * (b ≫ a)
  refine ⟨x,hx,?_⟩
  apply translated_dual_surjective C good a (h hx)
  intro w
  obtain ⟨y,hy,hy',hw⟩ := full w
  have hy0 : dualFieldZero F ≫ y = x := Over.OverMorphism.ext hy
  have hz : dualFieldZero F ≫ π = 𝟙 _ := Over.OverMorphism.ext (dualSection_proj F)
  let z := (y ≫ f) * (π ≫ a)⁻¹
  have hzero : dualFieldZero F ≫ z = A.origin := by
    unfold z
    rw [MonObj.comp_mul,GrpObj.comp_inv,← Category.assoc,hy0,← Category.assoc,hz,Category.id_comp]
    exact mul_inv_cancel _
  let q : DualPoint A.variety A.origin :=
    ⟨z.left,congrArg (fun r : fieldSource F ⟶ A.variety => r.left) hzero,Over.w z⟩
  have hb : z ≫ b = π := Over.OverMorphism.ext (Over.w z)
  have he : z ≫ τ = y ≫ f := by
    unfold τ
    rw [MonObj.comp_mul,Category.comp_id,← Category.assoc,hb]
    exact inv_mul_cancel_right _ _
  have eq : q.val ≫ τ.left = y.left ≫ f.left :=
    congrArg (fun r : dualFieldSource F ⟶ A.variety => r.left) he
  have hq : ⊤ ≤ (q.val ≫ τ.left) ⁻¹ᵁ C.U := by rw [eq]; exact hy'
  refine ⟨q,⟨y,hy0,rfl⟩,hq,?_⟩
  have transport (u v : Spec (.of (DualNumber F)) ⟶ A.variety.left) (e : u = v)
      (hu : ⊤ ≤ u ⁻¹ᵁ C.U) (hv : ⊤ ≤ v ⁻¹ᵁ C.U) :
      curveDualEval C.U u hu = curveDualEval C.U v hv := by subst v; rfl
  intro j
  exact (congrArg (fun r : Γ(A.variety.left,C.U) →+* DualNumber F => (r (C.coord j)).snd)
    (transport _ _ eq hq hy')).trans (hw j)

end Q484.Curve
