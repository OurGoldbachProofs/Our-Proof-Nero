import Q484.Arch.ComplexExponential
import Q484.Geometry.AmbientGroup

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical

namespace Q484.Arch
open Q484.Geometry Q484.Readout Q484.TangentBase
attribute [local instance] VectorExtension.ambientTopology
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}
set_option maxHeartbeats 2400000

theorem complexExponential.continuous (h : complexExponential E exp)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ)) :
    Continuous (exp.comp t.symm.toLinearMap.toAddMonoidHom :
      (Fin n → ℂ) →+ E.ambientPoints ℂ) := by
  have := E.ambientTopologicalAddGroup ℂ
  let a := exp.comp t.symm.toLinearMap.toAddMonoidHom
  apply continuous_of_continuousAt_zero a
  unfold ContinuousAt VectorExtension.ambientTopology fieldPointTopology
  apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
  rintro _ ⟨U,s,V,hV,rfl⟩ ⟨h0,hv⟩
  have hu : pointSupport E.total E.origin ∈ U := by
    change (a 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U at h0
    rw [map_zero, ← map_zero (restrictPoints E.total (fieldPointArrow K ℂ))] at h0
    change (0 : E.points).toMul.left ((fieldSpecMap K ℂ) (⊥ : PrimeSpectrum ℂ)) ∈ U at h0
    rw [Subsingleton.elim ((fieldSpecMap K ℂ) (⊥ : PrimeSpectrum ℂ)) (⊥ : PrimeSpectrum K)] at h0
    exact h0
  let C : RegularChart E.total E.origin Unit := ⟨U, hu, fun _ => s⟩
  obtain ⟨f,hf,he,_⟩ := h.chart t C ()
  have hv0 : f 0 ∈ V := by
    obtain ⟨_, he0⟩ := he.self_of_nhds
    rw [he0]
    exact hv
  filter_upwards [he, hf.continuousAt.preimage_mem_nhds (hV.mem_nhds hv0)] with z hz hz'
  obtain ⟨hm, hez⟩ := hz
  refine ⟨hm, ?_⟩
  change C.eval (exp (t.symm z)).toMul hm () ∈ V
  rw [← hez]
  exact hz'

end Q484.Arch
