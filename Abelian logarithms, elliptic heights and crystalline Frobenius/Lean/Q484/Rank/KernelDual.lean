import Q484.Geometry.UniversalStatement
import Q484.Local.DualTranslate

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj
namespace Q484.Rank
noncomputable section

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)

private abbrev dualSource (K : Type) [Field K] := Over.mk (dualProjection K)

private def dualVars (c : Fin E.degree → K) (i : Fin E.degree) :
    Γ((dualSource K).left, ⊤) :=
  (Scheme.ΓSpecIso (.of (DualNumber K))).inv (TrivSqZeroExt.inr (c i))

def kernelDual (c : Fin E.degree → K) : Spec (.of (DualNumber K)) ⟶ E.total.left :=
  (E.kernel (dualSource K) (dualVars E c)).toMul.left

theorem kernelDual_base (c : Fin E.degree → K) :
    kernelDual E c ≫ E.total.hom = dualProjection K :=
  Over.w (E.kernel (dualSource K) (dualVars E c)).toMul

private theorem dualVar_fst (a : Γ((dualSource K).left, ⊤)) :
    ((Scheme.ΓSpecIso (.of (DualNumber K))).hom a).fst =
      (Scheme.ΓSpecIso (.of K)).hom ((dualZeroSection K).appTop a) := by
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)).symm a

private theorem dualVar_eval (c : Fin E.degree → K) (i : Fin E.degree) :
    (Scheme.ΓSpecIso (.of (DualNumber K))).hom (dualVars E c i) =
      TrivSqZeroExt.inr (c i) :=
  ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of (DualNumber K))).inv_hom_id
    (TrivSqZeroExt.inr (c i))

theorem kernelDual_injective : Function.Injective (kernelDual E) := by
  intro c d h
  have he : dualVars E c = dualVars E d :=
    E.faithful _ (Additive.toMul.injective (Over.OverMorphism.ext h))
  funext i
  have hh := congrArg (fun v => (Scheme.ΓSpecIso (.of (DualNumber K))).hom (v i))
    (show dualVars E c = dualVars E d from he)
  rw [dualVar_eval, dualVar_eval] at hh
  exact congrArg TrivSqZeroExt.snd hh

private theorem kernel_section_iff (v : Fin E.degree → Γ((dualSource K).left, ⊤)) :
    dualZeroSection K ≫ (E.kernel (dualSource K) v).toMul.left = E.origin.left ↔
    (fun i => (dualZeroSection K).appTop (v i)) = 0 := by
  let f : fieldSource K ⟶ dualSource K := Over.homMk (dualZeroSection K) (dualSection_proj K)
  have hn := E.natural f v
  constructor
  · intro h
    apply E.faithful (fieldSource K)
    rw [map_zero]
    exact hn.symm.trans (Additive.toMul.injective (Over.OverMorphism.ext h))
  · intro h
    change (fun i => f.left.appTop (v i)) = 0 at h
    rw [h, map_zero] at hn
    exact congrArg (fun y : E.points => y.toMul.left) hn

private theorem dual_origin :
    (0 : schemePoints A.variety (dualSource K)).toMul.left =
      dualProjection K ≫ A.origin.left := by
  let f : dualSource K ⟶ fieldSource K := Over.homMk (dualProjection K) (Category.comp_id _)
  exact congrArg (fun y : schemePoints A.variety (dualSource K) => y.toMul.left)
    (map_zero (restrictPoints A.variety f)).symm

theorem kernelDual_iff (z : Spec (.of (DualNumber K)) ⟶ E.total.left)
    (hz : z ≫ E.total.hom = dualProjection K) :
    (∃ c, kernelDual E c = z) ↔ dualZeroSection K ≫ z = E.origin.left ∧
      z ≫ E.projection.left = dualProjection K ≫ A.origin.left := by
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨(kernel_section_iff E (dualVars E c)).mpr ?_, ?_⟩
    · funext i
      apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).hom).injective
      change (Scheme.ΓSpecIso (.of K)).hom ((dualZeroSection K).appTop (dualVars E c i)) =
        (Scheme.ΓSpecIso (.of K)).hom 0
      rw [← dualVar_fst, dualVar_eval, map_zero]
      rfl
    · have h := (E.exactness (dualSource K) (E.kernel _ (dualVars E c))).mpr
        ⟨dualVars E c, rfl⟩
      exact (congrArg (fun y : schemePoints A.variety (dualSource K) => y.toMul.left) h).trans
        (dual_origin (A := A))
  · rintro ⟨h0,hp⟩
    let x : schemePoints E.total (dualSource K) := Additive.ofMul (Over.homMk z hz)
    have h : x ∈ (E.kernel (dualSource K)).range :=
      (E.exactness _ x).mp (Additive.toMul.injective
        (Over.OverMorphism.ext (hp.trans (dual_origin (A := A)).symm)))
    obtain ⟨v,hv⟩ := h
    have hsec := (kernel_section_iff E v).mp (by rw [hv]; exact h0)
    let c := fun i => ((Scheme.ΓSpecIso (.of (DualNumber K))).hom (v i)).snd
    have hc : dualVars E c = v := by
      funext i
      apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (DualNumber K))).hom).injective
      rw [dualVar_eval]
      refine TrivSqZeroExt.ext ?_ rfl
      have hi : (dualZeroSection K).appTop (v i) = 0 := congrFun hsec i
      rw [dualVar_fst, hi, map_zero]
      rfl
    refine ⟨c, ?_⟩
    unfold kernelDual
    rw [hc, hv]
    rfl

theorem kernelDual_unique (z : Spec (.of (DualNumber K)) ⟶ E.total.left)
    (hz : z ≫ E.total.hom = dualProjection K)
    (h₀ : dualZeroSection K ≫ z = E.origin.left)
    (hp : z ≫ E.projection.left = dualProjection K ≫ A.origin.left) :
    ∃! c, kernelDual E c = z := by
  obtain ⟨c,hc⟩ := (kernelDual_iff E z hz).mpr ⟨h₀,hp⟩
  exact ⟨c, hc, fun d hd => kernelDual_injective E (hd.trans hc.symm)⟩

end
end Q484.Rank
