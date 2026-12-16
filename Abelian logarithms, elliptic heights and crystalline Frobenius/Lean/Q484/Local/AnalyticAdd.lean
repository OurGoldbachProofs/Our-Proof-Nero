import Q484.Local.AnalyticPull
import Q484.Local.AnalyticTensor
import Q484.Local.GraphAdd
import Q484.Local.AffineContinuous

open AlgebraicGeometry CategoryTheory Filter Topology Q484.Geometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Q484.Local
attribute [local instance] chartAlgebra

set_option maxHeartbeats 1500000 in
theorem analyticAdd {K E : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup E] [NormedSpace K E]
    {ρ : Type*} [Fintype ρ] {A : Over (Spec (.of K))} [GrpObj A]
    {e : fieldSource K ⟶ A} (C : RegularChart A e ρ) (hC : IsAffineOpen C.U)
    (a b : E → {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U})
    (ha : ∀ f, AnalyticAt K (fun z => chartEvaluation C (a z).1 (a z).2 f) 0)
    (hb : ∀ f, AnalyticAt K (fun z => chartEvaluation C (b z).1 (b z).2 f) 0)
    (h0 : pointSupport A ((a 0).1 * (b 0).1) ∈ C.U) :
    ∃ c : E → {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U},
      (∀ᶠ z in 𝓝 0, (c z).1 = (a z).1 * (b z).1) ∧
      ∀ f, AnalyticAt K (fun z => chartEvaluation C (c z).1 (c z).2 f) 0 := by
  classical
  let ev := fun z : E => (graphTensorEval C C (a z).1 (b z).1 (a z).2 (b z).2).toRingHom
  let F := graphAdd C C hC hC
  have hp (z : E) : Spec.map (CommRingCat.ofHom (ev z)) ≫ F =
      ((a z).1 * (b z).1).left := graphAdd_points C C hC hC _ _ _ _
  have han : ∀ t, AnalyticAt K (fun z => ev z t) 0 :=
    analytic_graphTensorEval C C a b ha hb
  have ho : (Spec.map (CommRingCat.ofHom (ev 0)) ≫ F) (⊥ : PrimeSpectrum K) ∈ C.U := by
    rw [hp]; exact h0
  have he := affineSupportContinuousAt ev (fun t => (han t).continuousAt)
  have hm : ∀ᶠ z in 𝓝 0, pointSupport A ((a z).1 * (b z).1) ∈ C.U := by
    filter_upwards [he.eventually ((F ⁻¹ᵁ C.U).isOpen.mem_nhds ho)] with z hz
    change (Spec.map (CommRingCat.ofHom (ev z)) ≫ F) (⊥ : PrimeSpectrum K) ∈ C.U at hz
    rw [hp] at hz
    exact hz
  let c := fun z : E => if h : pointSupport A ((a z).1 * (b z).1) ∈ C.U then
      (⟨(a z).1 * (b z).1, h⟩ : {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U})
    else a z
  refine ⟨c, ?_, fun f => analyticPull F C.U f ev han ho _ ?_⟩
  · filter_upwards [hm] with z hz
    simp only [c, dite_eq_left hz]
  · intro z hz
    revert hz
    rw [hp]
    intro hz
    change pointSupport A ((a z).1 * (b z).1) ∈ C.U at hz
    simp only [c, dite_eq_left hz]
    rfl

end Q484.Local
