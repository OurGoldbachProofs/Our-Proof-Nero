import Q484.Local.InvariantBase
import Q484.Local.DualDerivative

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj
namespace Q484.Readout
noncomputable section
variable {K : Type} [Field K] {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A}
  [GrpObj A] {ρ : Type} [Fintype ρ] (C : RegularChart A e ρ) (hU : IsAffineOpen C.U)

def sectionConstants : K →+* Γ(A.left,C.U) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ A.hom.appLE ⊤ C.U (by simp)).hom

private theorem sectionSpec_eval {L : Type} [Field L] {X : Scheme.{0}} {U : X.Opens}
    (h : IsAffineOpen U) (f : Spec (.of L) ⟶ X) (hu : ⊤ ≤ f ⁻¹ᵁ U) :
    Spec.map (f.appLE U ⊤ hu ≫ (Scheme.ΓSpecIso (.of L)).hom) ≫ h.fromSpec = f := by
  rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec f h
    (isAffineOpen_top _) hu, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem invariantBaseDerivation {o : fieldSource K ⟶ A} (he : o = 1) (v : lieSpace A o) :
    letI := (sectionConstants C).toAlgebra
    ∃ D : Derivation K Γ(A.left,C.U) Γ(A.left,C.U),
      ∀ (L : Type) [Field L] [Algebra K L] (x : Over.mk (fieldSpecMap K L) ⟶ A)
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
  obtain ⟨F, hF, hfst⟩ := dualSections hU _ hz
  have hcF : CommRingCat.ofHom (algebraMap K Γ(A.left,C.U)) ≫ F =
      CommRingCat.ofHom (algebraMap K (DualNumber Γ(A.left,C.U))) := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    change Spec.map F ≫ chartBase K Γ(A.left,C.U) = _
    rw [← hc, ← Category.assoc, hF, Over.w]
    change dualProjection Γ(A.left,C.U) ≫ chartBase K Γ(A.left,C.U) = _
    unfold dualProjection chartBase
    rw [← Spec.map_comp]
    rfl
  let Falg : Γ(A.left,C.U) →ₐ[K] DualNumber Γ(A.left,C.U) :=
    { F.hom with
      commutes' := fun a => congrArg (fun ψ : CommRingCat.of K ⟶
        CommRingCat.of (DualNumber Γ(A.left,C.U)) => ψ a) hcF }
  refine ⟨dualDerivative Falg hfst, ?_⟩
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

end
end Q484.Readout
