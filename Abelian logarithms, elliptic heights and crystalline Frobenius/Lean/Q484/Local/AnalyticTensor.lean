import Q484.Local.GraphChart

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped TensorProduct

namespace Q484.Local
attribute [local instance] chartAlgebra

theorem analytic_graphTensorEval {K E : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup E] [NormedSpace K E]
    {ρ σ : Type*} [Fintype ρ] [Fintype σ]
    {A : Over (Spec (.of K))} [GrpObj A] {e d : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (D : RegularChart A d σ)
    (a : E → {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U})
    (b : E → {x : fieldSource K ⟶ A // pointSupport A x ∈ D.U})
    (ha : ∀ f, AnalyticAt K (fun z => chartEvaluation C (a z).1 (a z).2 f) 0)
    (hb : ∀ f, AnalyticAt K (fun z => chartEvaluation D (b z).1 (b z).2 f) 0)
    (t : Γ(A.left, C.U) ⊗[K] Γ(A.left, D.U)) :
    AnalyticAt K (fun z => graphTensorEval C D (a z).1 (b z).1 (a z).2 (b z).2 t) 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    simpa only [graphTensorEval, Algebra.TensorProduct.lift_tmul, Pi.mul_def] using
      (ha x).mul (hb y)
  | add x y hx hy =>
    simpa only [map_add, Pi.add_def] using hx.add hy

end Q484.Local
