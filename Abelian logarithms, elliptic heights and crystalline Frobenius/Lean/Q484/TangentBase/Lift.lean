import Q484.Spread.ChartProjection
import Q484.Spread.ChartDual
import Q484.TangentBase.Scalar

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local Q484.Spread
namespace Q484.TangentBase
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A}
    {B : Over (Spec (.of L))} {d : fieldSource L ⟶ B}
    (π : B.left ⟶ A.left) (h₀ : d.left ≫ π = fieldSpecMap K L ≫ e.left)
    (hp : IsPullback π B.hom A.hom (fieldSpecMap K L))

include hp in
theorem lift_dual (φ : Lie.localRing A e →+* DualNumber L)
    (hf : ∀ a, (φ a).fst = algebraMap K L (Lie.augmentation A e a))
    (hc : ∀ k, φ (Lie.constants A e k) = TrivSqZeroExt.inl (algebraMap K L k)) :
    ∃ w : lieSpace B d, (lieDualPoint w).comp (localPull π h₀) = φ := by
  let f := Spec.map (CommRingCat.ofHom φ) ≫ A.left.fromSpecStalk (pointSupport A e)
  let g := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom L L))
  have h : f ≫ A.hom = g ≫ fieldSpecMap K L := by
    unfold f g fieldSpecMap
    rw [Category.assoc, stalk_to_base, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hc))
  have hz : dualZeroSection L ≫ hp.lift f g h = d.left := by
    apply hp.hom_ext
    · rw [Category.assoc, hp.lift_fst, h₀, ← stalk_to_point e]
      unfold f dualZeroSection fieldSpecMap
      rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
      have he : CommRingCat.ofHom φ ≫
          CommRingCat.ofHom (TrivSqZeroExt.fstHom L L L).toRingHom =
          CommRingCat.ofHom (Lie.augmentation A e) ≫ CommRingCat.ofHom (algebraMap K L) :=
        CommRingCat.hom_ext (RingHom.ext hf)
      rw [he]
    · rw [Category.assoc, hp.lift_snd, Over.w]
      unfold g dualZeroSection
      rw [← Spec.map_comp]
      exact Spec.map_id _
  obtain ⟨w, hw⟩ := tangentPoint_exists (e := d) (hp.lift f g h) hz (hp.lift_snd _ _ _)
  refine ⟨w, ?_⟩
  have hproj := tangentPoint_proj π h₀ w
  rw [hw, hp.lift_fst] at hproj
  have he := Spec.map_injective ((cancel_mono (A.left.fromSpecStalk (pointSupport A e))).mp
    hproj.symm)
  exact congrArg (fun r : Lie.localRing A e ⟶ CommRingCat.of (DualNumber L) => r.hom) he

include hp in
theorem tangent_lift (v : lieSpace A e) :
    ∃ w : lieSpace B d, ∀ a, Lie.eval B d w (localPull π h₀ a) =
      algebraMap K L (Lie.eval A e v a) := by
  obtain ⟨w, hw⟩ := lift_dual π h₀ hp (dualScalar L v) (fun _ => rfl)
    (dualScalar_constants L v)
  exact ⟨w, fun a => congrArg (fun r : Lie.localRing A e →+* DualNumber L =>
    (r a).snd) hw⟩

end
end Q484.TangentBase
