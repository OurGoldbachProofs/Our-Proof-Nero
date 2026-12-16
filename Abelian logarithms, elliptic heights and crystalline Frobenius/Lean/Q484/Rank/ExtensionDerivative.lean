import Q484.Geometry.SmoothChart
import Q484.Spread.ChartDual

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Spread
open scoped CategoryTheory.MonObj
noncomputable section

variable {K : Type} [Field K]

attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

private theorem extension_ext {Y : Over (Spec (.of K))} {y : fieldSource K ⟶ Y}
    (v w : lieSpace Y y) (h : ∀ a, Lie.eval Y y v a = Lie.eval Y y w a) : v = w := by
  unfold lieSpace at v w ⊢
  apply Derivation.ext
  exact h

private theorem smooth_derivative_exists {X Y : Over (Spec (.of K))} (f : X ⟶ Y)
    [Smooth f.left] (x : fieldSource K ⟶ X) (y : fieldSource K ⟶ Y) (he : x ≫ f = y) :
    ∃ D : lieSpace X x →ₗ[K] lieSpace Y y, Function.Surjective D ∧
      ∀ v, tangentPoint (D v) = tangentPoint v ≫ f.left := by
  subst y
  have hp (v : lieSpace X x) : ∃ w : lieSpace Y (x ≫ f),
      tangentPoint w = tangentPoint v ≫ f.left := by
    apply tangentPoint_exists
    · rw [← Category.assoc, tangentPoint_zero]
      rfl
    · rw [Category.assoc, Over.w f]
      exact tangentPoint_base v
  choose d hd using hp
  have hd' (v : lieSpace X x) (a : Lie.localRing Y (x ≫ f)) :
      Lie.eval Y (x ≫ f) (d v) a = Lie.eval X x v (f.left.stalkMap (pointSupport X x) a) := by
    have ht : Spec.map (CommRingCat.ofHom (lieDualPoint (d v))) ≫
        Y.left.fromSpecStalk (pointSupport Y (x ≫ f)) =
        Spec.map (f.left.stalkMap (pointSupport X x) ≫ CommRingCat.ofHom (lieDualPoint v)) ≫
          Y.left.fromSpecStalk (pointSupport Y (x ≫ f)) := by
      erw [Spec.map_comp, Category.assoc]
      refine (hd v).trans ?_
      unfold tangentPoint
      rw [Category.assoc]
      exact congrArg (fun g => Spec.map (CommRingCat.ofHom (lieDualPoint v)) ≫ g)
        (Scheme.SpecMap_stalkMap_fromSpecStalk f.left (x := pointSupport X x)).symm
    have hh := Spec.map_injective
      ((cancel_mono (Y.left.fromSpecStalk (pointSupport Y (x ≫ f)))).mp ht)
    exact congrArg (fun g : Lie.localRing Y (x ≫ f) ⟶ CommRingCat.of (DualNumber K) =>
      (g a).snd) hh
  let D : lieSpace X x →ₗ[K] lieSpace Y (x ≫ f) :=
    { toFun := d
      map_add' := by
        intro v w
        apply extension_ext
        intro a
        simp only [hd', map_add, Pi.add_apply]
      map_smul' := by
        intro c v
        apply extension_ext
        intro a
        simp only [RingHom.id_apply, hd', map_smul, Pi.smul_apply] }
  refine ⟨D, ?_, hd⟩
  intro v
  obtain ⟨w, hw⟩ := tangentSurjectiveAt_of_smooth f x v
  exact ⟨w, extension_ext _ _ (fun a => (hd' w a).trans (hw a))⟩

variable {A : AbelianVariety K} (E : VectorExtension A)

private theorem extension_derivative_exists :
    ∃ D : lieSpace E.total E.origin →ₗ[K] lieSpace A.variety A.origin, Function.Surjective D ∧
      ∀ v, tangentPoint (D v) = tangentPoint v ≫ E.projection.left :=
  smooth_derivative_exists E.projection E.origin A.origin
    (congrArg Additive.toMul (map_zero (E.project (fieldSource K))))

def extensionDerivative : lieSpace E.total E.origin →ₗ[K] lieSpace A.variety A.origin :=
  (extension_derivative_exists E).choose

theorem extensionDerivative_surjective : Function.Surjective (extensionDerivative E) :=
  (extension_derivative_exists E).choose_spec.1

theorem extensionDerivative_point (v : lieSpace E.total E.origin) :
    tangentPoint (extensionDerivative E v) = tangentPoint v ≫ E.projection.left :=
  (extension_derivative_exists E).choose_spec.2 v

theorem tangentPoint_zero_vector (A : AbelianVariety K) :
    tangentPoint (0 : lieSpace A.variety A.origin) =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)) ≫ A.origin.left := by
  rw [← stalk_to_point A.origin, ← Spec.map_comp_assoc]
  rfl

end
end Q484.Rank
