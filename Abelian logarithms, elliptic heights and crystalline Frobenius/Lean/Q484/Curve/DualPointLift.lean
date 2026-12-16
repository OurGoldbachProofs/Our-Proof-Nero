import Q484.Curve.CurvePointEval
import Q484.Local.DualTranslate

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local
attribute [local instance] sectionAlgebra
noncomputable section
variable {F : Type} [Field F] (X : Over (Spec (.of F))) (U : X.left.Opens)
set_option maxHeartbeats 1200000

private theorem specLiftEval {R : CommRingCat.{0}} (hU : IsAffineOpen U)
    (v : Γ(X.left,U) ⟶ R) (q : Spec R ⟶ X.left)
    (e : q = Spec.map v ≫ hU.fromSpec) (h : ⊤ ≤ q ⁻¹ᵁ U) :
    q.appLE U ⊤ h ≫ (Scheme.ΓSpecIso R).hom = v := by
  apply Spec.map_injective
  apply (cancel_mono hU.fromSpec).mp
  rw [← e, Spec.map_comp, Category.assoc]
  have he := IsAffineOpen.SpecMap_appLE_fromSpec (X := Spec R) q hU
    (isAffineOpen_top (Spec R)) h
  rw [IsAffineOpen.fromSpec_top] at he
  erw [he, ← Scheme.isoSpec_Spec_hom]
  exact Iso.hom_inv_id_assoc _ _

theorem curvePointLift (hU : IsAffineOpen U) (ev : Γ(X.left,U) →ₐ[F] F) :
    ∃ (x : fieldSource F ⟶ X) (hx : pointSupport X x ∈ U), curvePointEval X U x hx = ev := by
  let x : fieldSource F ⟶ X :=
    Over.homMk (Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ hU.fromSpec) (by
      change (Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ hU.fromSpec) ≫ X.hom = 𝟙 _
      rw [Category.assoc, sectionAlgebra_fromSpec (A := X) U hU, ← Spec.map_comp,
        ← Spec.map_id]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact ev.commutes a)
  have h : ⊤ ≤ x.left ⁻¹ᵁ U := by
    intro y _
    change hU.fromSpec (Spec.map (CommRingCat.ofHom ev.toRingHom) y) ∈ (U : Set X.left)
    rw [← hU.range_fromSpec]
    exact Set.mem_range_self _
  refine ⟨x,h (show (⊥ : PrimeSpectrum F) ∈ (⊤ : (Spec (.of F)).Opens) from trivial),?_⟩
  apply AlgHom.ext
  intro a
  exact ConcreteCategory.congr_hom
    (specLiftEval X U hU (CommRingCat.ofHom ev.toRingHom) x.left rfl h) a

theorem curveDualPointLift (hU : IsAffineOpen U) (x : fieldSource F ⟶ X)
    (hx : pointSupport X x ∈ U) (v : Γ(X.left,U) →ₐ[F] DualNumber F)
    (hv : ∀ a, (v a).fst = curvePointEval X U x hx a) :
    ∃ (q : dualFieldSource F ⟶ X) (hq : ⊤ ≤ q.left ⁻¹ᵁ U),
      dualZeroSection F ≫ q.left = x.left ∧ ∀ a, curveDualEval U q.left hq a = v a := by
  let q : dualFieldSource F ⟶ X :=
    Over.homMk (Spec.map (CommRingCat.ofHom v.toRingHom) ≫ hU.fromSpec) (by
      change (Spec.map (CommRingCat.ofHom v.toRingHom) ≫ hU.fromSpec) ≫ X.hom = dualProjection F
      rw [Category.assoc, sectionAlgebra_fromSpec (A := X) U hU, ← Spec.map_comp]
      unfold dualProjection
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact v.commutes a)
  have hq : ⊤ ≤ q.left ⁻¹ᵁ U := by
    intro y _
    change hU.fromSpec (Spec.map (CommRingCat.ofHom v.toRingHom) y) ∈ (U : Set X.left)
    rw [← hU.range_fromSpec]
    exact Set.mem_range_self _
  refine ⟨q,hq,?_,fun a => ConcreteCategory.congr_hom
    (specLiftEval X U hU (CommRingCat.ofHom v.toRingHom) q.left rfl hq) a⟩
  have h : Spec.map (CommRingCat.ofHom (curvePointEval X U x hx).toRingHom) ≫
      hU.fromSpec = x.left := by
    have htop : ⊤ ≤ x.left ⁻¹ᵁ U := by
      intro y _
      change x.left y ∈ U
      rw [show y = (⊥ : PrimeSpectrum F) from Subsingleton.elim (α := PrimeSpectrum F) _ _]
      exact hx
    change Spec.map (x.left.appLE U ⊤ htop ≫ (Scheme.ΓSpecIso (.of F)).hom) ≫ hU.fromSpec = x.left
    rw [Spec.map_comp, Category.assoc]
    have he := IsAffineOpen.SpecMap_appLE_fromSpec (X := Spec (.of F)) x.left hU
      (isAffineOpen_top (Spec (.of F))) htop
    rw [IsAffineOpen.fromSpec_top] at he
    erw [he, ← Scheme.isoSpec_Spec_hom]
    exact Iso.hom_inv_id_assoc _ _
  change dualZeroSection F ≫ Spec.map (CommRingCat.ofHom v.toRingHom) ≫ hU.fromSpec = x.left
  rw [dualZeroSection, ← Category.assoc, ← Spec.map_comp, ← h]
  apply congrArg (fun u => Spec.map u ≫ hU.fromSpec)
  ext a
  exact hv a

end
end Q484.Curve



