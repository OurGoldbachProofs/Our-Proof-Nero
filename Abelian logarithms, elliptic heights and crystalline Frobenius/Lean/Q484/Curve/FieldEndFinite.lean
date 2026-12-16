import Q484.Curve.FieldEndLiftLaw

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {k F : Type} [Field k] [Field F] [Algebra k F]
    (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom] [IsMonHom iso.inv]

include iso in
theorem fieldEndFiniteInt (h : Module.Finite ℤ ↥(fieldEndRing A F)) :
    Module.Finite ℤ ↥(fieldEndRing B F) := by
  let e := modelPointEquiv A B iso
  letI : Module (fieldEndRing A F) A.points := fieldPointModule A F
  let j : fieldEndRing A F →+ (A.points → B.pointsOver F) := {
    toFun s x := e (s • x)
    map_zero' := by
      funext x
      refine (congrArg e ?_).trans (map_zero e)
      apply A.extend_injective F
      exact (fieldPointStable A F 0 x).choose_spec.trans (map_zero (A.extend F)).symm
    map_add' := by
      intro s t
      funext x
      exact (congrArg e (add_smul s t x)).trans (map_add e _ _) }
  let i : fieldEndRing B F →+ (A.points → B.pointsOver F) := {
    toFun s x := s.val (e x)
    map_zero' := rfl
    map_add' := by intro s t; rfl }
  have inj : Function.Injective i := by
    intro s t he
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    exact congrFun he y
  have sub (s : fieldEndRing B F) : i s ∈ LinearMap.range j.toIntLinearMap := by
    obtain ⟨g,hg,he⟩ := s.property
    refine ⟨fieldEnd A F (fieldEndLift A B iso g),?_⟩
    funext x
    change e (fieldEnd A F (fieldEndLift A B iso g) • x) = s.val (e x)
    rw [he]
    refine Eq.trans (congrArg e ?_) (fieldEndLift_point A B iso g x)
    apply A.extend_injective F
    refine (fieldPointStable A F (fieldEnd A F (fieldEndLift A B iso g)) x).choose_spec.trans ?_
    exact congrArg Additive.ofMul (Category.assoc (fieldPointArrow F F) x.toMul
      (fieldEndLift A B iso g))
  let u := i.toIntLinearMap.codRestrict (LinearMap.range j.toIntLinearMap) sub
  letI : Module.Finite ℤ ↥(LinearMap.range j.toIntLinearMap) :=
    Module.Finite.of_surjective j.toIntLinearMap.rangeRestrict (by
      rintro ⟨_,s,rfl⟩
      exact ⟨s,rfl⟩)
  exact Module.Finite.of_injective u (fun _ _ he => inj (congrArg Subtype.val he))

include iso in
theorem fieldEndFinite (h : Module.Finite ℤ ↥(fieldEndRing A F)) :
    FiniteDimensional ℚ (ℚ ⊗[ℤ] ↥(fieldEndRing B F)) := by
  letI := fieldEndFiniteInt A B iso h
  infer_instance

end Q484.Curve
