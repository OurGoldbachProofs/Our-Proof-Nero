import Q484.Local.GraphChart
import Q484.Local.TangentFlow

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
noncomputable section
attribute [local instance] chartAlgebra

variable {K : Type*} [NormedField K] {ρ : Type*} [Fintype ρ]
    {A : Over (Spec (.of K))} [GrpObj A] {e : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (hC : IsAffineOpen C.U)

set_option backward.isDefEq.respectTransparency false in
theorem chartPull_evaluation (x : fieldSource K ⟶ A) (hx : pointSupport A x ∈ C.U) :
    chartPull (chartEvaluation C x hx) ≫ affineChartPoint C hC =
      chartBaseArrow K K ≫ x := by
  apply Over.OverMorphism.ext
  have h := chartSpec_eval C hC (AlgHom.id K Γ(A.left, C.U))
    (chartEvaluation C x hx) x hx (fun _ => rfl)
  change Spec.map (CommRingCat.ofHom (chartEvaluation C x hx).toRingHom) ≫
    Spec.map (𝟙 (CommRingCat.of Γ(A.left, C.U))) ≫ hC.fromSpec = x.left at h
  rw [Spec.map_id, Category.id_comp] at h
  change Spec.map (CommRingCat.ofHom (chartEvaluation C x hx).toRingHom) ≫
    hC.fromSpec = Spec.map (𝟙 (CommRingCat.of K)) ≫ x.left
  rw [Spec.map_id, Category.id_comp]
  exact h

theorem dualTranslate_origin (v : lieSpace A e) (he : e = 1) :
    dualChartPull (chartEvaluation C e C.he) ≫
      dualTranslate (affineChartPoint C hC) (tangentOver v) =
        dualChartScalar K K ≫ tangentOver v := by
  have h : chartPull (chartEvaluation C e C.he) ≫ affineChartPoint C hC = 1 := by
    rw [chartPull_evaluation C hC e C.he]
    exact (congrArg (fun x : fieldSource K ⟶ A => chartBaseArrow K K ≫ x) he).trans
      (MonObj.comp_one (M := A) (chartBaseArrow K K))
  rw [dualTranslate_natural, h]
  unfold dualTranslate
  rw [MonObj.comp_one, one_mul]

set_option backward.isDefEq.respectTransparency false in
theorem dualTranslate_origin_left (v : lieSpace A e) (he : e = 1) :
    (dualChartPull (chartEvaluation C e C.he) ≫
      dualTranslate (affineChartPoint C hC) (tangentOver v)).left = tangentPoint v := by
  rw [dualTranslate_origin C hC v he]
  change Spec.map (CommRingCat.ofHom (dualScalarMap K K)) ≫ tangentPoint v = _
  have h : CommRingCat.ofHom (dualScalarMap K K) = 𝟙 (CommRingCat.of (DualNumber K)) := by
    ext a <;> rfl
  rw [h, Spec.map_id, Category.id_comp]

end
end Q484.Local
