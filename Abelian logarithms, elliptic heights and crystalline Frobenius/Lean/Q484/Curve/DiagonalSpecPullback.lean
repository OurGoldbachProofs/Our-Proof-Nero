import Q484.Curve.DiagonalOpenProjection
import Q484.Local.DualTranslate
namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (F A : Type) [Field F] [CommRing A] [Algebra F A]

abbrev diagRight := Spec.map (CommRingCat.ofHom
  (Algebra.TensorProduct.includeRight : A →ₐ[F] A ⊗[F] A).toRingHom)
abbrev diagLeft := Spec.map (CommRingCat.ofHom
  (Algebra.TensorProduct.includeLeft : A →ₐ[F] A ⊗[F] A).toRingHom)
abbrev diagSpec := Spec.map (CommRingCat.ofHom (affineMultiply F A).toRingHom)

theorem diagonalSpecPullback :
    IsPullback (diagRight F A) (diagLeft F A) (chartBase F A) (chartBase F A) := by
  have h₁ : (pullbackSpecIso F A A).inv ≫ pullback.fst _ _ = diagLeft F A :=
    pullbackSpecIso_inv_fst' F A A
  have h₂ : (pullbackSpecIso F A A).inv ≫ pullback.snd _ _ = diagRight F A :=
    pullbackSpecIso_inv_snd F A A
  apply IsPullback.flip
  refine IsPullback.of_iso_pullback ⟨?_⟩ (pullbackSpecIso F A A).symm h₁ h₂
  rw [← h₁, ← h₂, Category.assoc, Category.assoc, pullback.condition]

theorem diagSpec_right : diagSpec F A ≫ diagRight F A = 𝟙 _ := by
  unfold diagSpec diagRight
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  ext a
  change affineMultiply F A ((1 : A) ⊗ₜ[F] a) = a
  simp [affineMultiply]

theorem diagSpec_left : diagSpec F A ≫ diagLeft F A = 𝟙 _ := by
  unfold diagSpec diagLeft
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  ext a
  change affineMultiply F A (a ⊗ₜ[F] (1 : A)) = a
  simp [affineMultiply]

end
end Q484.Curve
