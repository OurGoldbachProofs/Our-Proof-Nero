import Q484.Spread.KernelSquare

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.Spread
open Q484.Geometry
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {F : Type} [Field F] {A : AbelianVariety F}
  {X : Over (Spec (.of F))} [GrpObj X] [IsCommMonObj X] {n : ℕ}
  (k : kernelTest F n ⟶ X)

def kernelValue (T : Over (Spec (.of F))) (v : Fin n → Γ(T.left, ⊤)) :
    schemePoints X T := Additive.ofMul ((coordinateEquiv T n).symm v ≫ k)

theorem kernelValue_natural {T U : Over (Spec (.of F))} (a : U ⟶ T)
    (v : Fin n → Γ(T.left, ⊤)) :
    restrictPoints X a (kernelValue k T v) = kernelValue k U (fun i => a.left.appTop (v i)) := by
  have h : a ≫ (coordinateEquiv T n).symm v =
      (coordinateEquiv U n).symm (fun i => a.left.appTop (v i)) := by
    apply (coordinateEquiv U n).injective
    rw [Equiv.apply_symm_apply]
    funext i
    change (a.left ≫ _).appTop (kernelVars F n i) = _
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact congrArg a.left.appTop (congrFun ((coordinateEquiv T n).apply_symm_apply v) i)
  exact congrArg Additive.ofMul ((Category.assoc a _ k).symm.trans
    (congrArg (fun b => b ≫ k) h))

variable (p : X ⟶ A.variety)
    (sq : IsPullback k (sourceArrow _) p (1 : fieldSource F ⟶ A.variety))

include sq in
theorem kernelValue_faithful (T : Over (Spec (.of F))) :
    Function.Injective (kernelValue k T) := by
  intro x y h
  apply (coordinateEquiv T n).symm.injective
  exact sq.hom_ext (congrArg Additive.toMul h) (source_unique _ _)

include sq in
theorem kernelValue_exact (T : Over (Spec (.of F))) (x : schemePoints X T) :
    Additive.ofMul (x.toMul ≫ p) = 0 ↔ ∃ v, kernelValue k T v = x := by
  constructor
  · intro h
    have w : x.toMul ≫ p = sourceArrow T ≫ (1 : fieldSource F ⟶ A.variety) := by
      rw [MonObj.comp_one]
      exact congrArg Additive.toMul h
    refine ⟨(coordinateEquiv T n) (sq.lift x.toMul (sourceArrow T) w), ?_⟩
    rw [kernelValue, Equiv.symm_apply_apply, sq.lift_fst]
    rfl
  · rintro ⟨v, rfl⟩
    apply congrArg Additive.ofMul
    change ((coordinateEquiv T n).symm v ≫ k) ≫ p = 1
    rw [Category.assoc, sq.w, MonObj.comp_one, MonObj.comp_one]

def rebuildExtension [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [Smooth p.left] [Surjective p.left] [IsMonHom p]
    (hs : IsPullback k (sourceArrow _) p (1 : fieldSource F ⟶ A.variety))
    (ha : ∀ T v w, kernelValue k T (v + w) = kernelValue k T v + kernelValue k T w) :
    VectorExtension A where
  total := X
  projection := p
  degree := n
  kernel T := {
    toFun := kernelValue k T
    map_add' := ha T
    map_zero' := by
      have h := ha T 0 0
      rw [zero_add] at h
      exact (add_left_cancel (h.symm.trans (add_zero _).symm)) }
  natural := fun a v => kernelValue_natural k a v
  faithful := kernelValue_faithful k p hs
  additive := fun _ x y => MonObj.mul_comp x.toMul y.toMul p
  exactness := kernelValue_exact k p hs

end
end Q484.Spread
