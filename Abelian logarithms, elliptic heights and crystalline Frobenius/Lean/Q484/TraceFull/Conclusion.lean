import Q484.TraceFull.Weighted
import Q484.TraceFull.Total

namespace Q484.TraceFull
open NumberField Q484.Upper Q484.Criterion Q484.Quant Q484.Spectral Q484.Tensor
open scoped NumberField Classical

variable {F U V L : Type} [Field F] [NumberField F] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V] [Fintype L] {Z : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

def TraceConclusion (q t : ℕ) (places : Finset (Ideal (𝓞 F)))
    (P R B C u a₀ : ℝ) (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (coord : U → V → Z →L[ℂ] ℂ) (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Z)
    (reference : ((Fin t → U) × (Fin t → V)) → ℝ) : Prop :=
  ∃ (lift : Ideal (𝓞 F) → L → F) (G : ((Fin t → U) × (Fin t → V)) → ℝ),
    (∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter (good v i),
      ‖σ (lift v i)‖ ≤ (2 : ℝ) ^ (P * R ^ (B + C + 2))) ∧
    (∀ j, ∃ n : ℤ, G j = 2 ^ q * (n : ℝ)) ∧
    ∀ rounded, frob (reference - rounded - G) ≤
      a₀ + (2 : ℝ) ^ (-(u ^ 390)) +
      ‖(∑ v ∈ places, ∑ i : L, ∑ σ ∈ Finset.univ.filter (good v i),
        σ (lift v i) • sampleTensorFrob coord t (Y v i σ)) - traceVector rounded‖

end Q484.TraceFull
