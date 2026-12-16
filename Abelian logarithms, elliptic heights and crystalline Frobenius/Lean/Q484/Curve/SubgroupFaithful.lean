import Q484.Curve.SubgroupTangent
import Q484.Curve.AugmentedEtale
import Q484.Rank.ClosedRealization
import Q484.Rank.BaseReduced

namespace Q484.Curve
open Q484.Geometry Q484.Rank Q484.Local Q484.Spread CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem subgroup_points_reverse (A : AbelianVariety k) {d : ℕ}
    (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (H J : AbelianVariety k) (i : H.variety ⟶ A.variety) (j : J.variety ⟶ A.variety)
    [IsMonHom i] [IsMonHom j] [IsClosedImmersion i.left] [IsClosedImmersion j.left]
    (incl : subgroupPoints H A i ≤ subgroupPoints J A j)
    (lie : subgroupLie J A j C ≤ subgroupLie H A i C) :
    subgroupPoints J A j ≤ subgroupPoints H A i := by
  letI := reduced_smooth_scheme H.variety.hom
  have lift (y : fieldSource k ⟶ H.variety) :
      ∃ x : fieldSource k ⟶ J.variety, x ≫ j = y ≫ i := by
    obtain ⟨x,hx⟩ := incl (show mapPoints H A i (Additive.ofMul y) ∈ subgroupPoints H A i from
      ⟨Additive.ofMul y,rfl⟩)
    exact ⟨x.toMul,congrArg Additive.toMul hx⟩
  obtain ⟨f,hf⟩ := closedLift j i lift
  have cj {T : Over (Spec (.of k))} {a b : T ⟶ J.variety} (e : a ≫ j = b ≫ j) : a = b :=
    Over.OverMorphism.ext ((cancel_mono j.left).mp
      (congrArg (fun z : T ⟶ A.variety => z.left) e))
  have : IsMonHom f := by
    apply isMonHom_of_additive
    intro T x y
    apply cj
    change ((x.toMul * y.toMul) ≫ f) ≫ j = ((x.toMul ≫ f) * (y.toMul ≫ f)) ≫ j
    rw [Category.assoc,hf,MonObj.mul_comp,MonObj.mul_comp,Category.assoc,Category.assoc,hf]
  have hd : dualLiftUnique f := by
    apply translate_dual_lift
    intro y hy
    obtain ⟨w,hw⟩ := tangentPoint_exists (A := J.variety) (e := J.origin) y.left
      (congrArg (fun t : fieldSource k ⟶ J.variety => t.left) hy) (Over.w y)
    obtain ⟨v,hv⟩ := lie (show chartDerivative
      (C.pull j (MonObj.one_comp (X := fieldSource k) j)) w ∈ subgroupLie J A j C from ⟨w,rfl⟩)
    obtain ⟨a,ha,ha'⟩ := mono_push H A i C v
    obtain ⟨b,hb,hb'⟩ := mono_push J A j C w
    have eq : a = b := good.2.1 (ha'.trans (hv.trans hb'.symm))
    have eqz : invariantTangent v ≫ f = y := by
      apply cj
      rw [Category.assoc,hf]
      apply Over.OverMorphism.ext
      change tangentPoint v ≫ i.left = y.left ≫ j.left
      rw [← ha,eq,hb,hw]
    refine ⟨invariantTangent v,⟨Over.OverMorphism.ext (tangentPoint_zero v),eqz⟩,?_⟩
    rintro z ⟨_,hz⟩
    apply Over.OverMorphism.ext
    apply (cancel_mono i.left).mp
    have eq' : z ≫ i = invariantTangent v ≫ i := by
      rw [← hf,← Category.assoc,hz,← Category.assoc,eqz]
    exact congrArg (fun t : dualFieldSource k ⟶ A.variety => t.left) eq'
  have : Etale f.left := hd.etale
  obtain ⟨hfin,hs⟩ := augmented_isogeny H J f
  rintro _ ⟨y,rfl⟩
  obtain ⟨x,rfl⟩ := mapPoints_surjective H J f y
  refine ⟨x,?_⟩
  apply Additive.toMul.injective
  change x.toMul ≫ i = (x.toMul ≫ f) ≫ j
  rw [Category.assoc,hf]

theorem subgroup_faithful (A : AbelianVariety k) {d : ℕ}
    (C : A.parameters (Fin d)) (good : A.goodParameters C)
    {I : Type} (H : I → AbelianVariety k) (i : ∀ t, (H t).variety ⟶ A.variety)
    [∀ t, IsMonHom (i t)] [∀ t, IsClosedImmersion (i t).left]
    (add : ∀ r s, ∃ u, subgroupLie (H u) A (i u) C =
      subgroupLie (H r) A (i r) C ⊔ subgroupLie (H s) A (i s) C ∧
      subgroupPoints (H r) A (i r) ≤ subgroupPoints (H u) A (i u) ∧
      subgroupPoints (H s) A (i s) ≤ subgroupPoints (H u) A (i u)) :
    ∀ r s, subgroupLie (H r) A (i r) C ≤ subgroupLie (H s) A (i s) C →
      subgroupPoints (H r) A (i r) ≤ subgroupPoints (H s) A (i s) := by
  intro r s h
  obtain ⟨u,hu,hp⟩ := add r s
  rw [sup_eq_right.mpr h] at hu
  exact hp.1.trans (subgroup_points_reverse A C good
    (H s) (H u) (i s) (i u) hp.2 hu.le)

end
end Q484.Curve

