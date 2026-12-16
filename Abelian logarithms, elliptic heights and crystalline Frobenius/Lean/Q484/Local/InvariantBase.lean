import Q484.Local.DualNaturality
import Q484.Local.DualSections
import Q484.Local.TangentGerm
import Q484.Geometry.Chart

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
noncomputable section
universe u
variable {K : Type u} [Field K] {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A}

def invariantTangent (v : lieSpace A e) : dualFieldSource K ⟶ A :=
  Over.homMk (tangentPoint v) (tangentPoint_base v)

variable [GrpObj A] {ρ : Type*} [Fintype ρ] (C : RegularChart A e ρ) (hU : IsAffineOpen C.U)

private theorem sectionSpec_eval {L : Type u} [Field L] {X : Scheme.{u}} {U : X.Opens}
    (h : IsAffineOpen U) (f : Spec (.of L) ⟶ X) (hu : ⊤ ≤ f ⁻¹ᵁ U) :
    Spec.map (f.appLE U ⊤ hu ≫ (Scheme.ΓSpecIso (.of L)).hom) ≫ h.fromSpec = f := by
  rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec f h
    (isAffineOpen_top _) hu, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem invariantBase (he : e = 1) (v : lieSpace A e) :
    ∃ D : Γ(A.left,C.U) → Γ(A.left,C.U),
      ∀ (L : Type u) [Field L] [Algebra K L] (x : Over.mk (fieldSpecMap K L) ⟶ A)
        (hx : x.left (⊥ : PrimeSpectrum L) ∈ C.U),
      ∃ φ : Γ(A.left,C.U) →+* DualNumber L,
        Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec =
          (dualTranslate x (invariantTangent v)).left ∧
        ∀ s, (φ s).snd = sectionValue C.U (D s) x.left hx := by
  let m : K →+* Γ(A.left,C.U) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ A.hom.appLE ⊤ C.U (by simp)).hom
  letI : Algebra K Γ(A.left,C.U) := m.toAlgebra
  have hc : hU.fromSpec ≫ A.hom = chartBase K Γ(A.left,C.U) := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec A.hom (isAffineOpen_top _) hU (by simp),
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  let a : Over.mk (chartBase K Γ(A.left,C.U)) ⟶ A := Over.homMk hU.fromSpec hc
  have ht : dualFieldZero K ≫ invariantTangent v = 1 := by
    apply Over.OverMorphism.ext
    exact (tangentPoint_zero v).trans (congrArg (fun z : fieldSource K ⟶ A => z.left) he)
  have hz : dualZeroSection Γ(A.left,C.U) ≫ (dualTranslate a (invariantTangent v)).left =
      hU.fromSpec :=
    congrArg (fun z => Over.Hom.left z) (dualTranslate_zero a (invariantTangent v) ht)
  obtain ⟨F, hF, _⟩ := dualSections hU _ hz
  refine ⟨fun s => (F s).snd, ?_⟩
  intro L _ _ x hx
  have hu : ⊤ ≤ x.left ⁻¹ᵁ C.U := by
    intro y _
    change x.left y ∈ C.U
    rw [Subsingleton.elim (α := PrimeSpectrum L) y ⊥]
    exact hx
  let q := x.left.appLE C.U ⊤ hu ≫ (Scheme.ΓSpecIso (.of L)).hom
  have hq : Spec.map q ≫ hU.fromSpec = x.left := by
    exact sectionSpec_eval (L := L) hU x.left hu
  have hm : CommRingCat.ofHom m ≫ q = CommRingCat.ofHom (algebraMap K L) := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    change Spec.map q ≫ chartBase K Γ(A.left,C.U) = _
    rw [← hc, ← Category.assoc, hq]
    exact Over.w x
  let f : Γ(A.left,C.U) →ₐ[K] L :=
    { q.hom with
      commutes' := fun b => congrArg (fun ψ : CommRingCat.of K ⟶ CommRingCat.of L => ψ b) hm }
  have hf : chartPull f ≫ a = x := by
    apply Over.OverMorphism.ext
    exact hq
  refine ⟨(dualChartMap f).comp F.hom, ?_, fun _ => rfl⟩
  change Spec.map (F ≫ CommRingCat.ofHom (dualChartMap f)) ≫ hU.fromSpec = _
  rw [Spec.map_comp, Category.assoc, hF]
  exact congrArg (fun z => Over.Hom.left z) ((dualTranslate_natural f a
    (invariantTangent v)).trans (congrArg (fun y => dualTranslate y (invariantTangent v)) hf))

set_option backward.isDefEq.respectTransparency false in
theorem invariantBase_germ {L : Type u} [Field L] {B : Over (Spec (.of L))}
    {d : fieldSource L ⟶ B} (w : lieSpace B d)
    {X : Scheme.{u}} (U : X.Opens) (h : IsAffineOpen U) (f : B.left ⟶ X)
    (hx : f (pointSupport B d) ∈ U) (φ : Γ(X,U) →+* DualNumber L)
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫ h.fromSpec = tangentPoint w ≫ f)
    (s : Γ(X,U)) :
    Lie.eval B d w (B.left.presheaf.germ (f ⁻¹ᵁ U) (pointSupport B d) hx (f.app U s)) =
      (φ s).snd := by
  have hh : CommRingCat.ofHom φ = X.presheaf.germ U _ hx ≫
      f.stalkMap (pointSupport B d) ≫ CommRingCat.ofHom (lieDualPoint w) := by
    apply Spec.map_injective
    apply (cancel_mono h.fromSpec).mp
    have hs : Spec.map (X.presheaf.germ U _ hx) ≫ h.fromSpec =
        X.fromSpecStalk (f (pointSupport B d)) := h.fromSpecStalk_eq_fromSpecStalk hx
    rw [hφ, Spec.map_comp, Category.assoc, hs,
      Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk]
    unfold tangentPoint
    rw [Category.assoc]
  have he := congrArg (fun ψ : Γ(X,U) ⟶ CommRingCat.of (DualNumber L) => ψ s) hh
  change φ s = lieDualPoint w (f.stalkMap (pointSupport B d) (X.presheaf.germ U _ hx s)) at he
  rw [f.germ_stalkMap_apply] at he
  exact congrArg TrivSqZeroExt.snd he.symm
end
end Q484.Local
