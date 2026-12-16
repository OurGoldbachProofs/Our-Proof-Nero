import Q484.Geometry.RegularExp
import Q484.Geometry.Trivial
import Q484.Geometry.LocalNorm
import Q484.Local.AmbientInverse

open AlgebraicGeometry CategoryTheory Filter Topology Q484.TangentBase Q484.Local
open scoped CategoryTheory.MonObj
namespace Q484.Geometry

attribute [local instance] pointAnalyticTopology VectorExtension.ambientTopology

set_option maxHeartbeats 1000000 in
theorem VectorExtension.local_exp_all (p : ℕ) [Fact p.Prime]
    {K : Type} [Field K] (L : Type) [NontriviallyNormedField L] [CompleteSpace L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {d : ℕ}
    (C : E.parameters (Fin d)) (good : E.goodParameters C) :
    ∃ exp : (Fin d → L) → E.ambientPoints L, ContinuousAt exp 0 ∧ exp 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : (Fin d → L) × (Fin d → L)), exp (z.1 + z.2) = exp z.1 + exp z.2) ∧
      HasFDerivAt (E.ambientCoord C ∘ exp) (ContinuousLinearMap.id L (Fin d → L)) 0 ∧
      ∀ {b : ℕ} (D : E.parameters (Fin b)), AnalyticAt L (E.ambientCoord D ∘ exp) 0 := by
  let _ := ambientBaseFinite E.total L
  let _ := ambientBaseSeparated E.total L
  let i := ambientAddEquiv E.total L
  obtain ⟨s,hs,hs0,ha,hd,hr⟩ := regularExpAll p (Q484.TangentBase.baseChart L C)
    (baseOrigin_one L E) (local_norm p L).2.1 (E.ambientCoord C ∘ i.symm)
    (ambient_value L E C) (baseChart_good L C good)
  refine ⟨i.symm ∘ s, (E.ambientAddEquiv_symm_continuous L).continuousAt.comp hs,
    by simp [hs0], ?_, hd, ?_⟩
  · filter_upwards [ha] with z hz
    simp only [Function.comp_apply, hz, map_add]
  · intro b D
    exact hr (Q484.TangentBase.baseChart L D) (E.ambientCoord D ∘ i.symm) (ambient_value L E D)

end Q484.Geometry

