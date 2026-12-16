import Q484.Curve.StollProjective
import Q484.Curve.StollVeryAmple
import Q484.Curve.StollScheme
import Q484.Geometry.ClosedDense
import Q484.Geometry.AdaptedParameters

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry TopologicalSpace
noncomputable section
attribute [local instance] Lie.localAlgebra
theorem stoll_augmentation_section {K : Type} [Field K] {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A} (U : A.left.Opens) (hu : pointSupport A e ∈ U)
    (s : Γ(A.left, U)) :
    Lie.augmentation A e (A.left.presheaf.germ U (pointSupport A e) hu s) =
      sectionValue U s e.left hu := by
  have he' : ⊤ ≤ e.left ⁻¹ᵁ U := by
    intro y _
    change e.left y ∈ U
    have hy : y = (⊥ : PrimeSpectrum K) := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [hy]
    exact hu
  have heq : A.left.presheaf.germ U (pointSupport A e) hu ≫
      (A.left.presheaf.stalkCongr (.of_eq
        (show pointSupport A e = e.left (IsLocalRing.closedPoint K) from
          congrArg e.left (Subsingleton.elim (α := PrimeSpectrum K) _ _)))).hom ≫
      Scheme.stalkClosedPointTo e.left =
      e.left.appLE U ⊤ he' ≫ (Scheme.ΓSpecIso (.of K)).hom := by
    erw [TopCat.Presheaf.stalkCongr_hom, ← Category.assoc,
      TopCat.Presheaf.germ_stalkSpecializes, Scheme.germ_stalkClosedPointTo,
      Scheme.Hom.appLE, Category.assoc]
    rfl
  exact congrArg (fun u : Γ(A.left, U) ⟶ CommRingCat.of K => u s) heq
variable {k : Type} [Field k] (C : Over (Spec (.of k)))
local notation "Pts" => (fieldSource k ⟶ C)

def stollResidue (x : Pts) : stollStalk C x →ₐ[k] k where
  toRingHom := Lie.augmentation C x
  commutes' a := by
    change Lie.augmentation C x (C.left.presheaf.germ ⊤ (pointSupport C x) trivial
      (baseConstant C a)) = a
    exact (stoll_augmentation_section (A := C) (e := x) ⊤ trivial (baseConstant C a)).trans
      (sectionValue_baseConstant C x a)

variable [IsAlgClosed k] [IsProper C.hom] [IsIntegral C.left]

theorem stoll_open_point {U : C.left.Opens} (h : (U : Set C.left).Nonempty) :
    ∃ x : Pts, pointSupport C x ∈ U := by
  obtain ⟨z,hz,hc⟩ := dense_iff_inter_open.mp (dense_closedPoints_over_field C) U U.isOpen h
  obtain ⟨x,rfl⟩ := exists_point_of_closed C z hc
  exact ⟨x,hz⟩

theorem stoll_section_ext {U : C.left.Opens} (a b : Γ(C.left,U))
    (e : ∀ (x : Pts) (h : pointSupport C x ∈ U),
      sectionValue U a x.left h = sectionValue U b x.left h) : a = b := by
  by_contra h
  have hn : (C.left.basicOpen (a-b) : Set C.left).Nonempty := by
    by_contra he
    apply h
    apply sub_eq_zero.mp
    apply (basicOpen_eq_bot_iff _).mp
    exact bot_unique fun z hz => (he ⟨z,hz⟩).elim
  obtain ⟨x,hx⟩ := stoll_open_point C hn
  have hu := C.left.basicOpen_le (a-b) hx
  have unit := (C.left.mem_basicOpen (a-b) (pointSupport C x) hu).mp hx
  apply (unit.map (Lie.augmentation C x)).ne_zero
  rw [map_sub,map_sub,stoll_augmentation_section,stoll_augmentation_section,e x hu,sub_self]




set_option maxHeartbeats 1200000 in
theorem stoll_chart_from_sections {J : Type} (v : Pts → J → k)
    (nz : ∀ x, v x ≠ 0)
    (U : J → C.left.Opens) (r : ∀ i, J → Γ(C.left,U i))
    (mem : ∀ x i, pointSupport C x ∈ U i ↔ v x i ≠ 0)
    (val : ∀ x i (h : pointSupport C x ∈ U i) j,
      sectionValue (U i) (r i j) x.left h = v x j / v x i) :
    ∃ w : J → C.left.functionField, ∀ x i, v x i ≠ 0 → w i ≠ 0 ∧
      ∀ j, ∃ u : stollStalk C x, algebraMap (stollStalk C x) C.left.functionField u = w j / w i ∧
        stollResidue C x u = v x j / v x i := by
  classical
  obtain ⟨x₀,_⟩ := stoll_open_point C (U := ⊤) (by exact Set.univ_nonempty)
  obtain ⟨a,ha⟩ : ∃ a, v x₀ a ≠ 0 := by
    by_contra! h
    exact nz x₀ (funext h)
  have h₀ := (mem x₀ a).mpr ha
  letI : Nonempty (U a) := ⟨⟨_,h₀⟩⟩
  let w (j : J) := C.left.germToFunctionField (U a) (r a j)
  refine ⟨w,?_⟩
  intro x i hi
  have h₁ := (mem x i).mpr hi
  letI : Nonempty (U i) := ⟨⟨_,h₁⟩⟩
  let V := U a ⊓ U i
  have hV : (V : Set C.left).Nonempty :=
    nonempty_preirreducible_inter (U a).isOpen (U i).isOpen ⟨_,h₀⟩ ⟨_,h₁⟩
  obtain ⟨y,hy⟩ := stoll_open_point C hV
  have left : V ≤ U a := inf_le_left
  have right : V ≤ U i := inf_le_right
  have hwi : w i ≠ 0 := by
    intro h
    have he : r a i = 0 := C.left.germToFunctionField_injective (U a)
      (h.trans (map_zero _).symm)
    apply div_ne_zero ((mem y i).mp (right hy)) ((mem y a).mp (left hy))
    rw [← val y a (left hy) i,he]
    unfold sectionValue
    rw [map_zero,map_zero]
  refine ⟨hwi,?_⟩
  intro j
  let p := C.left.presheaf.map (homOfLE left).op
  let q := C.left.presheaf.map (homOfLE right).op
  have eq : q (r i j) * p (r a i) = p (r a j) := by
    apply stoll_section_ext C
    intro z hz
    rw [← stoll_augmentation_section,map_mul,map_mul,stoll_augmentation_section,
      stoll_augmentation_section]
    unfold p q
    rw [sectionValue_restrict C z right,sectionValue_restrict C z left,
      sectionValue_restrict C z left]
    exact (congrArg₂ (· * ·) (val z i (right hz) j) (val z a (left hz) i)).trans
      ((div_mul_div_cancel₀ ((mem z i).mp (right hz))).trans (val z a (left hz) j).symm)
  have hf := congrArg (C.left.presheaf.germ V (pointSupport C y) hy) eq
  unfold p q at hf
  rw [map_mul,C.left.presheaf.germ_res_apply,C.left.presheaf.germ_res_apply,
    C.left.presheaf.germ_res_apply] at hf
  have hg := congrArg (algebraMap (stollStalk C y) C.left.functionField) hf
  rw [map_mul] at hg
  simp only [Scheme.algebraMap_germ_eq_germToFunctionField] at hg
  refine ⟨C.left.presheaf.germ (U i) (pointSupport C x) h₁ (r i j),?_,?_⟩
  · rw [eq_div_iff hwi,Scheme.algebraMap_germ_eq_germToFunctionField]
    exact hg
  · exact (stoll_augmentation_section (A := C) (e := x) (U i) h₁ (r i j)).trans (val x i h₁ j)



theorem stoll_chart_of_embedding {J : Type} (Y : AbelianVariety k)
    (g : C ⟶ Y.variety) (v : Y.points → J → k) (emb : stollProjectiveEmbedding Y v) :
    ∃ w : J → C.left.functionField, ∀ x i, v (stollCurvePoints C Y g x) i ≠ 0 →
      w i ≠ 0 ∧ ∀ j, ∃ u : stollStalk C x,
        algebraMap (stollStalk C x) C.left.functionField u = w j / w i ∧
        stollResidue C x u = v (stollCurvePoints C Y g x) j / v (stollCurvePoints C Y g x) i := by
  classical
  obtain ⟨nz,_,U,_,hu⟩ := emb
  choose r hr hv using fun i => (hu i).2.2
  refine stoll_chart_from_sections C (fun x => v (stollCurvePoints C Y g x))
    (fun _ => nz _) (fun i => g.left ⁻¹ᵁ U i)
    (fun i j => g.left.appLE (U i) _ le_rfl (r i j)) (fun x i => (hu i).2.1 (stollCurvePoints C Y g x)) ?_
  intro x i h j
  exact (sectionValue_pullLE g.left (U i) (g.left ⁻¹ᵁ U i) le_rfl (r i j) x.left h).trans
    (hv i (stollCurvePoints C Y g x) h j)

open Q484.Rank
open scoped CategoryTheory.MonObj

theorem stoll_chart_of_projection {J : Type} (A Y : AbelianVariety k)
    (f : C ⟶ A.variety) (π : A.variety ⟶ Y.variety) [IsMonHom π]
    (v : Y.points → J → k) (emb : stollProjectiveEmbedding Y v) :
    ∃ w : J → C.left.functionField, ∀ x i, v (mapPoints A Y π (stollCurvePoints C A f x)) i ≠ 0 →
      w i ≠ 0 ∧ ∀ j, ∃ u : stollStalk C x,
        algebraMap (stollStalk C x) C.left.functionField u = w j / w i ∧
        stollResidue C x u = v (mapPoints A Y π (stollCurvePoints C A f x)) j /
          v (mapPoints A Y π (stollCurvePoints C A f x)) i := by
  obtain ⟨w,hw⟩ := stoll_chart_of_embedding C Y (f ≫ π) v emb
  refine ⟨w,?_⟩
  intro x
  have eq : mapPoints A Y π (stollCurvePoints C A f x) = stollCurvePoints C Y (f ≫ π) x := by
    apply Additive.toMul.injective
    exact Category.assoc x f π
  rw [eq]
  exact hw x

end
end Q484.Curve
