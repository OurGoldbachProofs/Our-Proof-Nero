import Q484.Spectral.ImageTarget
import Q484.Spectral.ProbeActualTest

namespace Q484.Spectral
open Q484.Tensor

theorem targetAxioms {Γ : Type*} {Δ : Set (ℝ × ℝ) → ℝ}
    (targets : Set ImageTarget) (G : Γ → WholePlane Δ)
    (ordinary : ∀ T ∈ targets, T.ordinary)
    (limit : NormalizedProbeLimit (targetImages targets) Δ G) :
    ProbeImageAxioms (targetImages targets) G := by
  refine ⟨limit, ?_, ?_⟩
  · intro f hf S _ x D _
    obtain ⟨T, hT, a, p, h⟩ := hf
    rw [h.value, (ordinary T hT).zero, mul_zero]
  · intro f hf S _ o D _ V hV
    obtain ⟨T, hT, a, p, h⟩ := hf
    rw [h.value]
    change a * T.cost S (fun _ => p o) D V = 0
    rw [(ordinary T hT).collapse S (p o) D V hV, mul_zero]

end Q484.Spectral
