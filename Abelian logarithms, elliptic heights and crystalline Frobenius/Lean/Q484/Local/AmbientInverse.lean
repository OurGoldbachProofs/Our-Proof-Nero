import Q484.Local.RegularTransport
import Q484.Local.AmbientValue
import Q484.Local.AmbientFinite
import Q484.TangentBase.Good

open AlgebraicGeometry CategoryTheory Filter Topology Q484.Geometry Q484.TangentBase
open scoped CategoryTheory.MonObj

namespace Q484.Local
attribute [local instance] pointAnalyticTopology VectorExtension.ambientTopology

set_option maxHeartbeats 800000 in
theorem ambientInverse (p : ℕ) [Fact p.Prime]
    {K L : Type} [Field K] [NontriviallyNormedField L] [CompleteSpace L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [Algebra K L] {d : ℕ}
    {A : AbelianVariety K} (E : VectorExtension A) (C : E.parameters (Fin d))
    (ultra : ∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖) (good : E.goodParameters C) :
    ∃ s : (Fin d → L) → E.ambientPoints L, ContinuousAt s 0 ∧ s 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : E.ambientPoints L), s (E.ambientCoord C x) = x) ∧
      (∀ᶠ x in 𝓝 (0 : Fin d → L), E.ambientCoord C (s x) = x) ∧
      AnalyticAt L (fun z : (Fin d → L) × (Fin d → L) => E.ambientCoord C (s z.1 + s z.2)) 0 ∧
      AnalyticAt L (fun x : Fin d → L => E.ambientCoord C (-s x)) 0 := by
  letI := ambientBaseFinite E.total L
  letI := ambientBaseSeparated E.total L
  exact regularTransport p (Q484.TangentBase.baseChart L C) (baseOrigin_one L E) ultra
    (ambientAddEquiv E.total L) (E.ambientAddEquiv_continuous L)
    (E.ambientAddEquiv_symm_continuous L) (E.ambientCoord C) (ambient_value L E C)
    (baseChart_good L C good)

end Q484.Local

