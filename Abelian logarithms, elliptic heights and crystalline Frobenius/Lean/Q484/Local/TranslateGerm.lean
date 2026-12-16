import Q484.Geometry.Translations
import Q484.Geometry.Lie
import Q484.Local.ChartBridge

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Local
noncomputable section

variable {K : Type*} [NormedField K] {ρ : Type*} [Fintype ρ]
    {A : Over (Spec (.of K))} [GrpObj A] {e : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (he : e = (0 : schemePoints A (fieldSource K)).toMul)
    (x : fieldSource K ⟶ A) (hx : pointSupport A x ∈ C.U)

include he in
theorem translateOrigin :
    e.left ≫ (pointTranslation (Additive.ofMul x)).left = x.left := by
  have h : e ≫ pointTranslation (Additive.ofMul x) = x := by
    rw [he, pointTranslation_apply, add_zero]
    rfl
  exact congrArg (fun y : fieldSource K ⟶ A => y.left) h

include he hx in
theorem translateOrigin_mem :
    pointSupport A e ∈ (pointTranslation (Additive.ofMul x)).left ⁻¹ᵁ C.U := by
  change (e.left ≫ (pointTranslation (Additive.ofMul x)).left) (⊥ : PrimeSpectrum K) ∈ C.U
  rw [translateOrigin he x]
  exact hx

def translateGerm (he : e = (0 : schemePoints A (fieldSource K)).toMul)
    (x : fieldSource K ⟶ A) (hx : pointSupport A x ∈ C.U) :
    Γ(A.left, C.U) →+* Lie.localRing A e :=
  ((pointTranslation (Additive.ofMul x)).left.app C.U ≫
    A.left.presheaf.germ _ (pointSupport A e) (translateOrigin_mem C he x hx)).hom

theorem translateGerm_constants (a : K) :
    translateGerm C he x hx (chartConstants C a) = Lie.constants A e a := by
  let t := pointTranslation (Additive.ofMul x)
  let V := t.left ⁻¹ᵁ C.U
  have h : A.hom.appLE ⊤ C.U (by simp) ≫ t.left.app C.U =
      A.hom.appLE ⊤ V (by simp) := by
    rw [← Scheme.Hom.appLE_eq_app t.left (U := C.U)]
    refine (Scheme.Hom.appLE_comp_appLE t.left A.hom ⊤ C.U V (by simp) le_rfl).trans ?_
    rw [Over.w t]
  have hg : A.hom.appLE ⊤ V (by simp) ≫
      A.left.presheaf.germ V (pointSupport A e) (translateOrigin_mem C he x hx) =
      A.hom.appTop ≫ A.left.presheaf.germ ⊤ (pointSupport A e) trivial := by
    simp only [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
    rfl
  have H := congrArg (fun u => u ≫ A.left.presheaf.germ V
    (pointSupport A e) (translateOrigin_mem C he x hx)) h
  exact congrArg (fun u : Γ(Spec (.of K), ⊤) ⟶ Lie.localRing A e =>
    u ((Scheme.ΓSpecIso (.of K)).inv a)) (H.trans hg)

theorem germ_augmentation_section (U : A.left.Opens) (hu : pointSupport A e ∈ U)
    (s : Γ(A.left, U)) :
    Lie.augmentation A e (A.left.presheaf.germ U (pointSupport A e) hu s) =
      sectionValue U s e.left hu := by
  have he' : ⊤ ≤ e.left ⁻¹ᵁ U := by
    intro y _
    change e.left y ∈ U
    have hy : y = (⊥ : PrimeSpectrum K) := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [hy]
    exact hu
  have heq : A.left.presheaf.germ U (pointSupport A e) hu ≫
      (A.left.presheaf.stalkCongr (.of_eq
        (show pointSupport A e = e.left (IsLocalRing.closedPoint K) from
          congrArg e.left (Subsingleton.elim (α := PrimeSpectrum K) _ _)))).hom ≫
      Scheme.stalkClosedPointTo e.left =
      e.left.appLE U ⊤ he' ≫ (Scheme.ΓSpecIso (.of K)).hom := by
    erw [TopCat.Presheaf.stalkCongr_hom, ← Category.assoc,
      TopCat.Presheaf.germ_stalkSpecializes, Scheme.germ_stalkClosedPointTo,
      Scheme.Hom.appLE, Category.assoc]
    rfl
  exact congrArg (fun u : Γ(A.left, U) ⟶ CommRingCat.of K => u s) heq

theorem translateGerm_augmentation (s : Γ(A.left, C.U)) :
    Lie.augmentation A e (translateGerm C he x hx s) = chartEvaluation C x hx s := by
  let t := pointTranslation (Additive.ofMul x)
  let V := t.left ⁻¹ᵁ C.U
  have hv := translateOrigin_mem C he x hx
  have H : ⊤ ≤ e.left ⁻¹ᵁ V := by
    intro y _
    change e.left y ∈ V
    have hy : y = (⊥ : PrimeSpectrum K) := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [hy]
    exact hv
  have Hx : ⊤ ≤ x.left ⁻¹ᵁ C.U := by
    intro y _
    change x.left y ∈ C.U
    have hy : y = (⊥ : PrimeSpectrum K) := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [hy]
    exact hx
  have heq : t.left.app C.U ≫ e.left.appLE V ⊤ H = x.left.appLE C.U ⊤ Hx := by
    rw [← Scheme.Hom.appLE_eq_app t.left (U := C.U)]
    refine (Scheme.Hom.appLE_comp_appLE e.left t.left C.U V ⊤ le_rfl H).trans ?_
    have aux : ∀ (y : Spec (.of K) ⟶ A.left) (hy : ⊤ ≤ y ⁻¹ᵁ C.U),
        y = x.left → y.appLE C.U ⊤ hy = x.left.appLE C.U ⊤ Hx := by
      intro y hy eq
      subst y
      rfl
    exact aux _ _ (translateOrigin he x)
  refine (germ_augmentation_section (e := e) V hv (t.left.app C.U s)).trans ?_
  exact congrArg (fun u : Γ(A.left, C.U) ⟶ Γ(Spec (.of K), ⊤) =>
    (Scheme.ΓSpecIso (.of K)).hom (u s)) heq

end
end Q484.Local


