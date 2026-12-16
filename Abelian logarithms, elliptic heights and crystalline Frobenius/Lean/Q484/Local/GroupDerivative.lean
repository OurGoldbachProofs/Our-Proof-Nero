import Q484.Local.DualDerivative
import Q484.Local.DualSections
import Q484.Local.DualTranslate
import Q484.Local.ChartBridge

open CategoryTheory AlgebraicGeometry Q484.Geometry TrivSqZeroExt
open scoped CategoryTheory.MonObj

namespace Q484.Local
noncomputable section

attribute [local instance] chartAlgebra

variable {K : Type*} [NormedField K] {ρ : Type*} [Fintype ρ]
    {A : Over (Spec (.of K))} [GrpObj A] {e : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (hU : IsAffineOpen C.U)

set_option backward.isDefEq.respectTransparency false in
theorem chartBase_fromSpec :
    hU.fromSpec ≫ A.hom = chartBase K Γ(A.left, C.U) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec A.hom (isAffineOpen_top _) hU (by simp),
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

def affineChartPoint : Over.mk (chartBase K Γ(A.left, C.U)) ⟶ A :=
  Over.homMk hU.fromSpec (chartBase_fromSpec C hU)

set_option backward.isDefEq.respectTransparency false in
theorem dualGroupSections (t : dualFieldSource K ⟶ A) (ht : dualFieldZero K ≫ t = 1) :
    ∃ F : Γ(A.left, C.U) →ₐ[K] DualNumber Γ(A.left, C.U),
      Spec.map (CommRingCat.ofHom F.toRingHom) ≫ hU.fromSpec =
        (dualTranslate (affineChartPoint C hU) t).left ∧
      ∀ a, (F a).fst = a := by
  let f := dualTranslate (affineChartPoint C hU) t
  have h : dualZeroSection Γ(A.left, C.U) ≫ f.left = hU.fromSpec :=
    congrArg (fun z => Over.Hom.left z) (dualTranslate_zero (affineChartPoint C hU) t ht)
  obtain ⟨φ, hφ, hz⟩ := dualSections hU f.left h
  have hc : CommRingCat.ofHom (algebraMap K Γ(A.left, C.U)) ≫ φ =
      CommRingCat.ofHom (algebraMap K (DualNumber Γ(A.left, C.U))) := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    change Spec.map φ ≫ chartBase K Γ(A.left, C.U) = _
    rw [← chartBase_fromSpec C hU, ← Category.assoc, hφ, Over.w]
    change dualProjection Γ(A.left, C.U) ≫ chartBase K Γ(A.left, C.U) = _
    unfold dualProjection chartBase
    rw [← Spec.map_comp]
    rfl
  let F : Γ(A.left, C.U) →ₐ[K] DualNumber Γ(A.left, C.U) :=
    { φ.hom with
      commutes' := fun a => congrArg (fun ψ : CommRingCat.of K ⟶
        CommRingCat.of (DualNumber Γ(A.left, C.U)) => ψ a) hc }
  exact ⟨F, hφ, hz⟩

end
end Q484.Local
