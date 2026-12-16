import Q484.Curve.StollDualRing
import Q484.Curve.StollDVR
import Q484.Spread.ChartDual

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Spread
noncomputable section
attribute [local instance] Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {k : Type} [Field k] (X : Over (Spec (.of k))) (x : fieldSource k ⟶ X)
local notation "R" => (stollStalk X x)


def stollDualPoint (D : Derivation k R R) : Spec (.of (DualNumber R)) ⟶ X.left :=
  Spec.map (CommRingCat.ofHom (stollDualLift D)) ≫ X.left.fromSpecStalk (pointSupport X x)

theorem stollDualPointBase (D : Derivation k R R) :
    stollDualPoint X x D ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber R))) := by
  unfold stollDualPoint
  rw [Category.assoc,stalk_to_base,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact stollDualLift_algebraMap D a

theorem stollDualPointZero (D : Derivation k R R) :
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) ≫ stollDualPoint X x D =
      X.left.fromSpecStalk (pointSupport X x) := by
  unfold stollDualPoint
  rw [← Spec.map_comp_assoc]
  change Spec.map (𝟙 (stollStalk X x)) ≫ _ = _
  rw [Spec.map_id,Category.id_comp]

theorem stollDualPair (D : Derivation k R R) (Z : Scheme.{0}) (π₁ π₂ : Z ⟶ X.left) (Δ : X.left ⟶ Z)
    (hpb : IsPullback π₁ π₂ X.hom X.hom) (h₁ : Δ ≫ π₁ = 𝟙 _) (h₂ : Δ ≫ π₂ = 𝟙 _) :
    ∃ q : Spec (.of (DualNumber R)) ⟶ Z, q ≫ π₁ = stollDualPoint X x D ∧
      q ≫ π₂ = stollDualPoint X x 0 ∧
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) ≫ q =
        X.left.fromSpecStalk (pointSupport X x) ≫ Δ := by
  have h := (stollDualPointBase X x D).trans (stollDualPointBase X x 0).symm
  refine ⟨hpb.lift _ _ h,hpb.lift_fst _ _ _,hpb.lift_snd _ _ _,?_⟩
  apply hpb.hom_ext
  · rw [Category.assoc,hpb.lift_fst,Category.assoc,h₁,Category.comp_id,stollDualPointZero]
  · rw [Category.assoc,hpb.lift_snd,Category.assoc,h₂,Category.comp_id,stollDualPointZero]

end
end Q484.Curve
