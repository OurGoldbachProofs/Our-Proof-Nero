import Q484.Spectral.ImageTargetTile
import Q484.Spectral.NetworkLawImages

namespace Q484.Spectral
open Q484.Tensor

theorem targetGeometry (targets : Set ImageTarget) (h : ∀ T ∈ targets, T.ordinary) :
    ImageGeometry (targetImages targets) := by
  constructor
  · intro f hf S _ _ x
    obtain ⟨T, hT, a, p, hp⟩ := hf
    obtain ⟨Q, t, ht, hv, he⟩ := (h T hT).normal S (p ∘ x)
    refine ⟨Q, a * t, mul_nonneg hp.positive.le ht, ?_, ?_⟩
    · intro D _ V hV
      exact (hp.value S x D V).trans
        ((congrArg (a * ·) (hv D V hV)).trans (mul_assoc _ _ _).symm)
    · intro I _ e D _ V hV
      exact (hp.value I (x ∘ e) D V).trans
        ((congrArg (a * ·) (he I e D V hV)).trans (mul_assoc _ _ _).symm)
  · intro f hf r x i j hij
    obtain ⟨T, hT, a, p, hp⟩ := hf
    rw [hp.value, hp.metric]
    exact congrArg (a * ·) ((h T hT).wire (p ∘ x) i j hij)
  · intro f hf r R x origin o hR
    exact hf.tile x origin o hR

end Q484.Spectral
