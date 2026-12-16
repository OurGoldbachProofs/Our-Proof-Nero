import Q484.Curve.StollSectionExpansion

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry TopologicalSpace
noncomputable section
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField
variable [Algebra k C.left.functionField] [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), Algebra k (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (K : (fieldSource k ⟶ C) →₀ ℤ)

theorem stollCanonicalGerm (x : Pts) (a : Fˣ)
    (ord : stollPrincipal C hxC π irr a x = K x) :
    ∃ g : stollSections C π irr K →ₗ[k] stollStalk C x,
      (∀ w, algebraMap (stollStalk C x) F (g w) = a.val * w.val) ∧ Function.Injective g := by
  let D := K - stollPrincipal C hxC π irr a
  have hx : D x = 0 := by simp [D,ord]
  obtain ⟨g,hg,hi⟩ := stollSectionGerm C π irr D x hx
  let f := (LinearMap.mul k F a.val).comp (stollSections C π irr K).subtype
  have mem (w : stollSections C π irr K) : f w ∈ stollSections C π irr D := by
    change a.val * w.val ∈ _
    by_cases h : w.val = 0
    · simp [h]
    let u := Units.mk0 _ h
    have hw : u.val ∈ stollSections C π irr K := w.property
    change (a*u).val ∈ _
    rw [stollSections_mem C hxC] at hw ⊢
    intro y
    have hy := hw y
    rw [stollPrincipal_mul, Finsupp.add_apply]
    unfold D
    rw [Finsupp.sub_apply]
    omega
  let l := f.codRestrict (stollSections C π irr D) mem
  refine ⟨g.comp l,fun w => hg (l w),hi.comp ?_⟩
  intro v w h
  apply Subtype.ext
  apply mul_left_cancel₀ a.ne_zero
  exact congrArg Subtype.val (show l v = l w from h)

theorem stollCanonicalExpansion (a : Pts → Fˣ)
    (ord : ∀ x, stollPrincipal C hxC π irr (a x) x = K x)
    (expand : ∀ x : Pts, stollStalk C x →ₐ[k] PowerSeries k)
    (param : ∀ x, expand x (π x) = PowerSeries.X) :
    ∃ g : ∀ x : Pts, stollSections C π irr K →ₗ[k] stollStalk C x,
      (∀ x w, algebraMap (stollStalk C x) F (g x w) = (a x).val * w.val) ∧
      (∀ x, Function.Injective (g x)) ∧ ∀ x, Function.Injective ((expand x).toLinearMap.comp (g x)) := by
  choose g hg hi using fun x => stollCanonicalGerm C hxC π irr K x (a x) (ord x)
  exact ⟨g,hg,hi,fun x => (dvr_expansion_injective (irr x) (expand x) (param x)).comp (hi x)⟩

end
end Q484.Curve
