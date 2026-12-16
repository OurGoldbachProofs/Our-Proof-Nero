import Q484.Geometry.Universal

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.Projection
open Q484.Geometry
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
  {X Y : Over (Spec (.of K))} (p : Y ⟶ X) (s : Y ⟶ E.total)

abbrev relation := Over.mk (pullback.fst p.left p.left ≫ Y.hom)

def relFirst : relation p ⟶ Y := Over.homMk (pullback.fst p.left p.left) rfl

def relSecond : relation p ⟶ Y := Over.homMk (pullback.snd p.left p.left) (by
  change _ = pullback.fst p.left p.left ≫ Y.hom
  rw [← Over.w p, ← Category.assoc, ← Category.assoc, pullback.condition])

theorem difference_mem (b : X ⟶ A.variety) (hs : s ≫ E.projection = p ≫ b) :
    ∃ c : Fin E.degree → Γ((relation p).left, ⊤),
      E.kernel (relation p) c =
        Additive.ofMul (relSecond p ≫ s) - Additive.ofMul (relFirst p ≫ s) := by
  apply (E.exactness _ _).mp
  change E.project _ (_ - _) = 0
  rw [map_sub, sub_eq_zero]
  have he : relFirst p ≫ p = relSecond p ≫ p := Over.OverMorphism.ext pullback.condition
  change Additive.ofMul ((relSecond p ≫ s) ≫ E.projection) =
    Additive.ofMul ((relFirst p ≫ s) ≫ E.projection)
  rw [Category.assoc, Category.assoc, hs, ← Category.assoc, ← Category.assoc, he]

variable (c : Fin E.degree → Γ((relation p).left, ⊤))
  (hc : E.kernel (relation p) c =
    Additive.ofMul (relSecond p ≫ s) - Additive.ofMul (relFirst p ≫ s))

include hc in
theorem difference_pull {V : Over (Spec (.of K))} (a d : V ⟶ Y)
    (h : a.left ≫ p.left = d.left ≫ p.left) :
    E.kernel V (fun i => (pullback.lift a.left d.left h).appTop (c i)) =
      Additive.ofMul (d ≫ s) - Additive.ofMul (a ≫ s) := by
  let u : V ⟶ relation p := Over.homMk (pullback.lift a.left d.left h) (by
    change _ ≫ pullback.fst p.left p.left ≫ Y.hom = _
    rw [pullback.lift_fst_assoc, Over.w])
  have hu : u ≫ relFirst p = a := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hv : u ≫ relSecond p = d := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  refine (E.natural u c).symm.trans ?_
  rw [hc, map_sub]
  change Additive.ofMul (u ≫ relSecond p ≫ s) - Additive.ofMul (u ≫ relFirst p ≫ s) = _
  rw [← Category.assoc, ← Category.assoc, hu, hv]

include hc in
theorem difference_cocycle (i : Fin E.degree) (Z : Scheme.{0}) (a d e : Z ⟶ Y.left)
    (had : a ≫ p.left = d ≫ p.left) (hde : d ≫ p.left = e ≫ p.left) :
    (pullback.lift a d had).appTop (c i) + (pullback.lift d e hde).appTop (c i) =
      (pullback.lift a e (had.trans hde)).appTop (c i) := by
  let V := Over.mk (a ≫ Y.hom)
  have hw (g : Z ⟶ Y.left) (hg : a ≫ p.left = g ≫ p.left) : g ≫ Y.hom = a ≫ Y.hom := by
    rw [← Over.w p, ← Category.assoc, ← Category.assoc, hg]
  let u : V ⟶ Y := Over.homMk a rfl
  let v : V ⟶ Y := Over.homMk d (hw d had)
  let w : V ⟶ Y := Over.homMk e (hw e (had.trans hde))
  have h₁ := difference_pull E p s c hc u v had
  have h₂ := difference_pull E p s c hc v w hde
  have h₃ := difference_pull E p s c hc u w (had.trans hde)
  have h : (fun j => (pullback.lift a d had).appTop (c j)) +
      (fun j => (pullback.lift d e hde).appTop (c j)) =
      (fun j => (pullback.lift a e (had.trans hde)).appTop (c j)) := by
    apply E.faithful V
    rw [map_add]
    exact (congrArg₂ (· + ·) h₁ h₂).trans ((by abel : _ =
      Additive.ofMul (w ≫ s) - Additive.ofMul (u ≫ s)).trans h₃.symm)
  exact congrFun h i

end
end Q484.Projection
