import Mathlib

namespace Q484.AddGraph
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- Pull the relative diagonal back along the pair of maps.  The
factorization applies to arbitrary test schemes, including nonreduced ones. -/
theorem closed_equalizer {K : Type} [Field K] {A T : Over (Spec (.of K))}
    [IsSeparated A.hom] (u v : T ⟶ A) :
    ∃ (G : Over (Spec (.of K))) (m : G ⟶ T),
      IsClosedImmersion m.left ∧ m ≫ u = m ≫ v ∧
      ∀ (S : Over (Spec (.of K))) (f : S ⟶ T), f ≫ u = f ≫ v →
        ∃ g : S ⟶ G, g ≫ m = f := by
  let pair := pullback.lift u.left v.left ((Over.w u).trans (Over.w v).symm)
  let diag := pullback.diagonal A.hom
  let p := pullback.fst pair diag
  let q := pullback.snd pair diag
  let G : Over (Spec (.of K)) := Over.mk (p ≫ T.hom)
  let m : G ⟶ T := Over.homMk p rfl
  refine ⟨G, m, ?_, ?_, ?_⟩
  · change IsClosedImmersion (pullback.fst pair (pullback.diagonal A.hom))
    infer_instance
  · apply Over.OverMorphism.ext
    change p ≫ u.left = p ≫ v.left
    have h : p ≫ pair = q ≫ diag := pullback.condition
    have h₁ := congrArg (fun a => a ≫ pullback.fst A.hom A.hom) h
    have h₂ := congrArg (fun a => a ≫ pullback.snd A.hom A.hom) h
    change (p ≫ pair) ≫ pullback.fst A.hom A.hom =
      (q ≫ diag) ≫ pullback.fst A.hom A.hom at h₁
    change (p ≫ pair) ≫ pullback.snd A.hom A.hom =
      (q ≫ diag) ≫ pullback.snd A.hom A.hom at h₂
    rw [Category.assoc, Category.assoc] at h₁ h₂
    simp only [pair, diag, pullback.diagonal, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
    exact h₁.trans h₂.symm
  · intro S f hf
    have h : f.left ≫ u.left = f.left ≫ v.left :=
      congrArg (fun a : S ⟶ A => a.left) hf
    have he : f.left ≫ pair = (f.left ≫ u.left) ≫ diag := by
      apply pullback.hom_ext
      · simp [pair, diag, pullback.diagonal]
      · simp [pair, diag, pullback.diagonal, h]
    let a := pullback.lift f.left (f.left ≫ u.left) he
    have ha : a ≫ p = f.left := pullback.lift_fst _ _ _
    have hw : a ≫ G.hom = S.hom := by
      change a ≫ p ≫ T.hom = S.hom
      rw [← Category.assoc, ha, Over.w]
    refine ⟨Over.homMk a hw, ?_⟩
    apply Over.OverMorphism.ext
    exact ha

end Q484.AddGraph
