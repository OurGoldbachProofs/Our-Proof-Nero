import Q484.Geometry.DualLiftUnique
import Q484.Rank.TangentMono
import Q484.Local.InvariantBase

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Spread Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {K : Type} [Field K]

theorem translate_dual_lift {X Y : Over (Spec (.of K))} [GrpObj X] [GrpObj Y]
    (f : X ⟶ Y) [IsMonHom f]
    (h : ∀ y : dualFieldSource K ⟶ Y, dualFieldZero K ≫ y = 1 →
      ∃! z : dualFieldSource K ⟶ X, dualFieldZero K ≫ z = 1 ∧ z ≫ f = y) :
    dualLiftUnique f := by
  intro x y hy
  let a : dualFieldSource K ⟶ X :=
    (Over.homMk (dualProjection K) (Category.comp_id _) : dualFieldSource K ⟶ fieldSource K) ≫ x
  have ha : dualFieldZero K ≫ a = x := by
    unfold a
    rw [← Category.assoc]
    have e : dualFieldZero K ≫
        (Over.homMk (dualProjection K) (Category.comp_id _) : dualFieldSource K ⟶ fieldSource K) =
        𝟙 (fieldSource K) := Over.OverMorphism.ext (dualSection_proj K)
    rw [e,Category.id_comp]
  let s : (dualFieldSource K ⟶ X) →* (fieldSource K ⟶ X) :=
    { toFun := fun z => dualFieldZero K ≫ z
      map_one' := MonObj.comp_one _
      map_mul' := fun u v => MonObj.comp_mul _ u v }
  let t : (dualFieldSource K ⟶ Y) →* (fieldSource K ⟶ Y) :=
    { toFun := fun z => dualFieldZero K ≫ z
      map_one' := MonObj.comp_one _
      map_mul' := fun u v => MonObj.comp_mul _ u v }
  let p : (dualFieldSource K ⟶ X) →* (dualFieldSource K ⟶ Y) :=
    { toFun := fun z => z ≫ f
      map_one' := MonObj.one_comp f
      map_mul' := fun u v => MonObj.mul_comp u v f }
  have hs : s a = x := ha
  have ht : t (p a) = t y := by
    change dualFieldZero K ≫ a ≫ f = dualFieldZero K ≫ y
    rw [← Category.assoc,ha,hy]
  obtain ⟨z,⟨hz,hf⟩,hu⟩ := h ((p a)⁻¹ * y) (by
    change t ((p a)⁻¹ * y) = 1
    rw [map_mul,map_inv,ht,inv_mul_cancel])
  change s z = 1 at hz
  change p z = _ at hf
  refine ⟨a*z,⟨?_,?_⟩,?_⟩
  · change s (a*z) = x
    rw [map_mul,hs,hz,mul_one]
  · change p (a*z) = y
    rw [map_mul,hf,mul_inv_cancel_left]
  · rintro w ⟨hw,hwf⟩
    change s w = x at hw
    change p w = y at hwf
    have he : a⁻¹ * w = z := by
      apply hu
      change s (a⁻¹*w) = 1 ∧ p (a⁻¹*w) = _
      rw [map_mul,map_inv,hs,hw,inv_mul_cancel,map_mul,map_inv,hwf]
      exact ⟨rfl,rfl⟩
    rw [← he,mul_inv_cancel_left]

theorem chart_dual_lift (C B : AbelianVariety K) (π : C.variety ⟶ B.variety)
    [IsMonHom π] {d : ℕ} (D : B.parameters (Fin d)) (hd : B.goodParameters D)
    (h : Function.Bijective (chartDerivative
      (D.pull π (MonObj.one_comp (X := fieldSource K) π)))) :
    dualLiftUnique π := by
  apply translate_dual_lift
  intro y hy
  obtain ⟨w,hw⟩ := tangentPoint_exists (A := B.variety) (e := B.origin) y.left
    (congrArg (fun t : fieldSource K ⟶ B.variety => t.left) hy) (Over.w y)
  obtain ⟨v,hv⟩ := h.2 (chartDerivative D w)
  obtain ⟨w',hw',hc⟩ := mono_push C B π D v
  have eq : w' = w := hd.2.1 (hc.trans hv)
  subst w'
  refine ⟨invariantTangent v,⟨Over.OverMorphism.ext (tangentPoint_zero v),
    Over.OverMorphism.ext (hw'.symm.trans hw)⟩,?_⟩
  rintro z ⟨hz,hzπ⟩
  obtain ⟨v',hv'⟩ := tangentPoint_exists (A := C.variety) (e := C.origin) z.left
    (congrArg (fun t : fieldSource K ⟶ C.variety => t.left) hz) (Over.w z)
  obtain ⟨u,hu,hu'⟩ := mono_push C B π D v'
  have he : u = w := by
    apply tangentPoint_injective
    rw [hu,hv',hw]
    exact congrArg (fun t : dualFieldSource K ⟶ B.variety => t.left) hzπ
  subst u
  have ev : v' = v := h.1 (hu'.symm.trans hv.symm)
  subst v'
  exact Over.OverMorphism.ext hv'.symm

#print axioms chart_dual_lift
end
end Q484.Curve
