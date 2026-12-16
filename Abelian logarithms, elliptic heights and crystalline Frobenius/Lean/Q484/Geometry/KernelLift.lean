import Q484.Arch.ExponentialCover
import Q484.Geometry.LinearLift
import Q484.Geometry.KernelAnalytic
import Q484.Geometry.KernelContinuity

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.Arch
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread
attribute [local instance] VectorExtension.ambientTopology
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}
set_option maxHeartbeats 2600000

theorem complexExponential.kernelLift (h : complexExponential E exp)
    (onto : Function.Surjective exp) [T2Space (E.ambientPoints ℂ)]
    [LocallyCompactSpace (E.ambientPoints ℂ)]
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) :
    ∃ u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ), ∀ v, exp (e (u v)) = E.ambientKernel ℂ v := by
  letI := E.ambientTopologicalAddGroup ℂ
  let t := baseCoordinates ℂ C good
  let a : (Fin n → ℂ) →+ E.ambientPoints ℂ := exp.comp t.symm.toLinearMap.toAddMonoidHom
  have hc : Continuous a := h.continuous t
  have ha : Function.Surjective a := onto.comp t.symm.surjective
  have ho := complexExp_isOpenMap a hc ha
  obtain ⟨w, hw, hw0, _, hl, U, hU, hi⟩ := h.inverse C good t (fun _ => rfl)
  have hz : E.ambientCoord C (0 : E.ambientPoints ℂ) = 0 := by
    rw [← map_zero (restrictPoints E.total (fieldPointArrow K ℂ)), E.ambientCoord_extend]
    funext i
    rw [VectorExtension.parameterValues, dite_eq_left C.he]
    exact (congrArg (algebraMap K ℂ) (good.1 i)).trans (map_zero _)
  obtain ⟨u,hu⟩ := linearLift_of_chart a (E.ambientKernel ℂ) ho
    (E.ambientKernel_continuous ℂ) (E.ambientCoord C) (E.analyticAt_ambientKernel ℂ C)
    hz w hw hw0 hl hU hi
  refine ⟨(t.symm.trans e.symm).toLinearMap.comp u, fun v => ?_⟩
  change exp (e (e.symm (t.symm (u v)))) = _
  rw [e.apply_symm_apply]
  exact hu v

end Q484.Arch
