import Q484.Local.TangentPoint
import Q484.Local.DualTranslate
import Q484.Geometry.Augmentation

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
namespace Q484.Spread
noncomputable section
universe u

variable {K : Type u} [Field K] {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A}
attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

theorem stalk_to_base :
    A.left.fromSpecStalk (pointSupport A e) ≫ A.hom =
      Spec.map (CommRingCat.ofHom (Lie.constants A e)) := by
  change _ = Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ A.hom.appTop ≫
    A.left.presheaf.germ ⊤ (pointSupport A e) trivial)
  rw [Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ,
    Category.assoc, Category.assoc, ← Scheme.toSpecΓ_naturality_assoc,
    ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
  simp

theorem stalk_to_point (e : fieldSource K ⟶ A) :
    Spec.map (CommRingCat.ofHom (Lie.augmentation A e)) ≫
      A.left.fromSpecStalk (pointSupport A e) = e.left := by
  have h := tangentPoint_zero (0 : lieSpace A e)
  unfold tangentPoint dualZeroSection at h
  rw [← Spec.map_comp_assoc] at h
  exact h

theorem tangentPoint_injective : Function.Injective (@tangentPoint K _ A e) := by
  intro v w h
  have he := Spec.map_injective ((cancel_mono (A.left.fromSpecStalk (pointSupport A e))).mp h)
  unfold lieSpace at v w ⊢
  apply Derivation.ext
  intro a
  exact congrArg (fun f : Lie.localRing A e ⟶ CommRingCat.of (DualNumber K) => (f a).snd) he

theorem stalk_factor {Z : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
    (f : Spec R ⟶ Z) (z : Z) (h : z = f (IsLocalRing.closedPoint R)) :
    ∃ φ : Z.presheaf.stalk z ⟶ R, Spec.map φ ≫ Z.fromSpecStalk z = f := by
  subst z
  exact ⟨Scheme.stalkClosedPointTo f, Scheme.Spec_stalkClosedPointTo_fromSpecStalk f⟩

theorem tangentPoint_exists (f : Spec (.of (DualNumber K)) ⟶ A.left)
    (h₀ : dualZeroSection K ≫ f = e.left) (hb : f ≫ A.hom = dualProjection K) :
    ∃ v : lieSpace A e, tangentPoint v = f := by
  have hh : pointSupport A e = f (IsLocalRing.closedPoint (DualNumber K)) := by
    obtain ⟨x,hx⟩ := dualZeroSection_surjective K (IsLocalRing.closedPoint (DualNumber K))
    rw [← hx, ← Scheme.Hom.comp_apply, h₀]
    exact congrArg e.left (Subsingleton.elim (α := PrimeSpectrum K) _ _)
  obtain ⟨φ,hφ⟩ := stalk_factor f (pointSupport A e) hh
  have hfst (a : Lie.localRing A e) : (φ a).fst = Lie.augmentation A e a := by
    have he : φ ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom =
        CommRingCat.ofHom (Lie.augmentation A e) := by
      apply Spec.map_injective
      apply (cancel_mono (A.left.fromSpecStalk (pointSupport A e))).mp
      rw [Spec.map_comp_assoc, hφ, stalk_to_point]
      exact h₀
    exact ConcreteCategory.congr_hom he a
  have hs (a : K) : (φ (Lie.constants A e a)).snd = 0 := by
    have he : CommRingCat.ofHom (Lie.constants A e) ≫ φ =
        CommRingCat.ofHom (TrivSqZeroExt.inlHom K K) := by
      apply Spec.map_injective
      rw [Spec.map_comp, ← stalk_to_base, ← Category.assoc, hφ]
      exact hb
    exact congrArg (fun ψ : CommRingCat.of K ⟶ CommRingCat.of (DualNumber K) => (ψ a).snd) he
  let v : Derivation K (Lie.localRing A e) K :=
    { toFun := fun s => (φ s).snd
      map_add' := fun s t => by rw [map_add]; rfl
      map_smul' := fun a s => by
        change (φ (Lie.constants A e a * s)).snd = a * (φ s).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, hs, hfst, Lie.augmentation_constants]
        change a * (φ s).snd + 0 * (φ s).fst = _
        rw [zero_mul, add_zero]
      map_one_eq_zero' := by change (φ 1).snd = 0; rw [map_one]; rfl
      leibniz' := fun s t => by
        change (φ (s*t)).snd = Lie.augmentation A e s * (φ t).snd +
          Lie.augmentation A e t * (φ s).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, mul_comm (Lie.augmentation A e t)]
        rfl }
  refine ⟨v, ?_⟩
  have he : CommRingCat.ofHom (lieDualPoint (A := A) (e := e) v) = φ := by
    ext a
    · exact (hfst a).symm
    · rfl
  unfold tangentPoint
  rw [he, hφ]

end
end Q484.Spread
