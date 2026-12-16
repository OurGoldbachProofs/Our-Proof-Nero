import Q484.Local.DualOrigin
import Q484.Local.TangentGerm

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
attribute [local instance] chartAlgebra

/- The linear coefficient of the section series at the identity equals
the given Lie vector applied to the germ of that section. -/
set_option backward.isDefEq.respectTransparency false in
theorem flowVelocity {K : Type*} [NormedField K] {ρ : Type*} [Fintype ρ]
    {A : Over (Spec (.of K))} [GrpObj A] {e : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (hC : IsAffineOpen C.U) (he : e = 1) (v : lieSpace A e)
    (F : Γ(A.left, C.U) →ₐ[K] DualNumber Γ(A.left, C.U))
    (hf : Spec.map (CommRingCat.ofHom F.toRingHom) ≫ hC.fromSpec =
      (dualTranslate (affineChartPoint C hC) (tangentOver v)).left)
    (f : Γ(A.left, C.U)) :
    chartEvaluation C e C.he (F f).snd =
      Lie.eval A e v (A.left.presheaf.germ C.U (pointSupport A e) C.he f) := by
  have h : CommRingCat.ofHom F.toRingHom ≫
      CommRingCat.ofHom (dualChartMap (chartEvaluation C e C.he)) =
      A.left.presheaf.germ C.U (pointSupport A e) C.he ≫
        CommRingCat.ofHom (lieDualPoint v) := by
    apply Spec.map_injective
    apply (cancel_mono hC.fromSpec).mp
    rw [Spec.map_comp, Category.assoc, hf]
    exact (dualTranslate_origin_left C hC v he).trans
      (tangentPoint_germ v C.U hC C.he).symm
  exact congrArg (fun ψ : Γ(A.left, C.U) ⟶ CommRingCat.of (DualNumber K) =>
    (ψ f).snd) h

end Q484.Local
