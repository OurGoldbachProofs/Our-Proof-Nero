import Q484.Spread.ChartProjection
import Q484.Spread.ChartDual
import Q484.Geometry.CompleteParameters

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
namespace Q484.Spread
noncomputable section
variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))}
  {e : fieldSource F ⟶ X} {d : fieldSource K ⟶ Y}
  (π : Y.left ⟶ X.left) (h₀ : d.left ≫ π = fieldSpecMap F K ≫ e.left)

theorem localPull_augmentation (a : Lie.localRing X e) :
    Lie.augmentation Y d (localPull π h₀ a) = algebraMap F K (Lie.augmentation X e a) := by
  have he : CommRingCat.ofHom (localPull π h₀) ≫ CommRingCat.ofHom (Lie.augmentation Y d) =
      CommRingCat.ofHom (Lie.augmentation X e) ≫ CommRingCat.ofHom (algebraMap F K) := by
    apply Spec.map_injective
    apply (cancel_mono (X.left.fromSpecStalk (pointSupport X e))).mp
    rw [Spec.map_comp_assoc, localPull_fromSpecStalk, ← Category.assoc, stalk_to_point,
      Spec.map_comp_assoc, stalk_to_point]
    exact h₀
  exact ConcreteCategory.congr_hom he a

theorem localPull_constants (hc : π ≫ X.hom = Y.hom ≫ fieldSpecMap F K) (a : F) :
    localPull π h₀ (Lie.constants X e a) = Lie.constants Y d (algebraMap F K a) := by
  have he : CommRingCat.ofHom (Lie.constants X e) ≫ CommRingCat.ofHom (localPull π h₀) =
      CommRingCat.ofHom (algebraMap F K) ≫ CommRingCat.ofHom (Lie.constants Y d) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← stalk_to_base, ← Category.assoc, localPull_fromSpecStalk,
      Category.assoc, hc, Spec.map_comp, ← stalk_to_base, Category.assoc]
  exact ConcreteCategory.congr_hom he a

theorem tangent_restrict_injective (hp : IsPullback π Y.hom X.hom (fieldSpecMap F K))
    {v w : lieSpace Y d}
    (h : ∀ a, Lie.eval Y d v (localPull π h₀ a) = Lie.eval Y d w (localPull π h₀ a)) : v = w := by
  apply tangentPoint_injective
  apply hp.hom_ext
  · rw [tangentPoint_proj π h₀ v, tangentPoint_proj π h₀ w]
    have he : CommRingCat.ofHom (localPull π h₀) ≫ CommRingCat.ofHom (lieDualPoint v) =
        CommRingCat.ofHom (localPull π h₀) ≫ CommRingCat.ofHom (lieDualPoint w) := by
      ext a
      · rfl
      · exact h a
    rw [he]
  · rw [tangentPoint_base, tangentPoint_base]

end
end Q484.Spread
