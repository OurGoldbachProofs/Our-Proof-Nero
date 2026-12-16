import Q484.Projection.TorsorCover
import Q484.Projection.TorsorDifference

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.Projection
open Q484.Geometry
noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
  {X Y : Over (Spec (.of K))}

theorem glue_corrected (p : Y ⟶ X) [EffectiveEpi p.left] (b : X ⟶ A.variety)
    (s : Y ⟶ E.total) (hs : s ≫ E.projection = p ≫ b)
    (c : Fin E.degree → Γ((relation p).left, ⊤))
    (hc : E.kernel (relation p) c =
      Additive.ofMul (relSecond p ≫ s) - Additive.ofMul (relFirst p ≫ s))
    (v : Fin E.degree → Γ(Y.left, ⊤))
    (hv : ∀ i, c i = (pullback.snd p.left p.left).appTop (v i) -
      (pullback.fst p.left p.left).appTop (v i)) :
    ∃ t : X ⟶ E.total, t ≫ E.projection = b := by
  let t := Additive.ofMul s - E.kernel Y v
  apply descendLift E p b t.toMul
  · have he : E.project Y (E.kernel Y v) = 0 := (E.exactness Y _).mpr ⟨v, rfl⟩
    have h : E.project Y t = Additive.ofMul (p ≫ b) := by
      dsimp only [t]
      rw [map_sub, he, sub_zero]
      exact congrArg Additive.ofMul hs
    exact congrArg Additive.toMul h
  · intro V a d had
    have he : a.left ≫ p.left = d.left ≫ p.left :=
      congrArg (fun g : V ⟶ X => g.left) had
    have hu := difference_pull E p s c hc a d he
    have hw : (fun i => (pullback.lift a.left d.left he).appTop (c i)) =
        (fun i => d.left.appTop (v i)) - (fun i => a.left.appTop (v i)) := by
      funext i
      rw [hv, map_sub]
      have h₁ := congrArg Scheme.Hom.appTop (pullback.lift_fst a.left d.left he)
      have h₂ := congrArg Scheme.Hom.appTop (pullback.lift_snd a.left d.left he)
      rw [Scheme.Hom.comp_appTop] at h₁ h₂
      exact congrArg₂ (· - ·) (ConcreteCategory.congr_hom h₂ (v i))
        (ConcreteCategory.congr_hom h₁ (v i))
    rw [hw, map_sub] at hu
    have h : restrictPoints E.total a t = restrictPoints E.total d t := by
      dsimp only [t]
      rw [map_sub, map_sub, E.natural, E.natural]
      change Additive.ofMul (a ≫ s) - _ = Additive.ofMul (d ≫ s) - _
      apply sub_eq_zero.mp
      calc
        _ = (E.kernel V (fun i => d.left.appTop (v i)) -
              E.kernel V (fun i => a.left.appTop (v i))) -
            (Additive.ofMul (d ≫ s) - Additive.ofMul (a ≫ s)) := by abel
        _ = 0 := sub_eq_zero.mpr hu
    exact congrArg Additive.toMul h

def AffineCechExact : Prop :=
  ∀ {Y X : Scheme.{0}} [IsAffine Y] [IsAffine X] (p : Y ⟶ X) [Flat p] [Surjective p]
    (c : Γ(pullback p p, ⊤)),
    (∀ (Z : Scheme.{0}) (a b d : Z ⟶ Y) (hab : a ≫ p = b ≫ p)
      (hbd : b ≫ p = d ≫ p), (pullback.lift a b hab).appTop c +
      (pullback.lift b d hbd).appTop c = (pullback.lift a d (hab.trans hbd)).appTop c) →
      ∃ v : Γ(Y, ⊤), c = (pullback.snd p p).appTop v - (pullback.fst p p).appTop v

theorem lift_of_affineCech (hex : AffineCechExact) [IsAffine X.left] (b : X ⟶ A.variety) :
    ∃ t : X ⟶ E.total, t ≫ E.projection = b := by
  obtain ⟨Y, p, s, hY, hp, hp', hs⟩ := affineLocalLift E b
  obtain ⟨c, hc⟩ := difference_mem E p s b hs
  choose v hv using fun i => hex p.left (c i) (difference_cocycle E p s c hc i)
  exact glue_corrected E p b s hs c hc v hv

end
end Q484.Projection
