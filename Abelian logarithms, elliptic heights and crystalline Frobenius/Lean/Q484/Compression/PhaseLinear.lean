import Q484.Compression.PhaseSub

noncomputable section
namespace Q484.Compression
open MvPolynomial
variable {ι σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (S : Finset (Finset ι)) (E : Matrix ↥S σ ℂ) (r : ι → ℂ)

def phaseCoordinates (x : σ) := ∑ c : ↥S, (∏ i ∈ c.val, r i) * E c x

theorem phase_linear :
    phase S (rowForm E) r =
      ∑ i : σ, C (phaseCoordinates S E r i) * X i := by
  simp only [phase, rowForm, phaseCoordinates, Finset.mul_sum, map_sum, map_mul,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem phase_linear_split (full : Finset σ) :
    phase S (rowForm E) r =
      (∑ i ∈ full, C (phaseCoordinates S E r i) * X i) +
      (∑ i ∈ fullᶜ, C (phaseCoordinates S E r i) * X i) := by
  rw [phase_linear, Finset.sum_add_sum_compl]

end Q484.Compression
