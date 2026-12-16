import Q484.Local.CurveContinuous
import Q484.Local.AnalyticPi

open AlgebraicGeometry CategoryTheory Q484.Local
open scoped CategoryTheory.MonObj

namespace Q484.Geometry

attribute [local instance] chartAlgebra

set_option backward.isDefEq.respectTransparency false in
theorem analyticOther {K E : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup E] [NormedSpace K E]
    {ρ : Type*} [Fintype ρ] {A : Over (Spec (.of K))} [GrpObj A]
    {e : fieldSource K ⟶ A} (C : RegularChart A e ρ) (hC : IsAffineOpen C.U)
    (u : E → {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U})
    (hzero : (u 0).1 = e)
    (han : ∀ f, AnalyticAt K (fun z => chartEvaluation C (u z).1 (u z).2 f) 0)
    {d : ℕ} (B : RegularChart A e (Fin d))
    (t : schemePoints A (fieldSource K) → Fin d → K)
    (ht : ∀ x hx, t (Additive.ofMul x) = B.evalK x hx) :
    AnalyticAt K (fun z => t (Additive.ofMul (u z).1)) 0 := by
  let ev := fun z => (chartEvaluation C (u z).1 (u z).2).toRingHom
  have he (z : E) : Spec.map (CommRingCat.ofHom (ev z)) ≫ hC.fromSpec = (u z).1.left := by
    have h := chartSpec_eval C hC (AlgHom.id K _) (chartEvaluation C (u z).1 (u z).2)
      (u z).1 (u z).2 (fun _ => rfl)
    change Spec.map _ ≫ Spec.map (𝟙 _) ≫ _ = _ at h
    rw [Spec.map_id, Category.id_comp] at h
    exact h
  have ho : (Spec.map (CommRingCat.ofHom (ev 0)) ≫ hC.fromSpec)
      (⊥ : PrimeSpectrum K) ∈ B.U := by
    rw [he, hzero]
    exact B.he
  apply analyticAtFinPi
  intro j
  refine analyticPull hC.fromSpec B.U (B.coord j) ev han ho
    (fun z => t (Additive.ofMul (u z).1) j) ?_
  intro z
  rw [he]
  intro hz
  exact congrFun (ht (u z).1 hz) j

end Q484.Geometry
