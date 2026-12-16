import Q484.Compression.DownsetEval

namespace Q484.Compression
open Finset MvPolynomial

variable {ι τ : Type*} [DecidableEq ι] (S : Finset (Finset ι))

noncomputable def phase (η : ↥S → MvPolynomial τ ℂ) (r : ι → ℂ) :
    MvPolynomial τ ℂ :=
  ∑ c : ↥S, C (∏ i ∈ c.val, r i) * η c

/-- Translate the multilinear phase before imposing either Taylor cutoff. -/
theorem phase_add (η : ↥S → MvPolynomial τ ℂ) (ρ Δ : ι → ℂ)
    (hS : ∀ c ∈ S, ∀ q ⊆ c, q ∈ S) :
    phase S η (ρ + Δ) =
      phase S (fun q => ∑ c : ↥S, C (cornerDownMatrix S ρ q c) * η c) Δ := by
  simp only [phase, Pi.add_apply, cornerDown_column S ρ Δ hS, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

end Q484.Compression
