import Q484.Tensor.AssignedFactors
import Q484.Spectral.GaussianDigits
import Q484.Spectral.EntryRound

namespace Q484.Tensor
open Q484.Spectral Q484.Upper Q484.Criterion Polynomial
open scoped Matrix.Norms.Operator
noncomputable section

variable {s d : ℕ} {κ : Type} [Fintype κ]

def assignedLeft (L : Matrix (EndIndex s d) κ ℂ) (x : Entry s d) : Matrix Unit κ ℂ :=
  Matrix.of fun _ j => L (x.1 2, x.2 1) j

def assignedRight (R : Matrix κ (EndIndex s d) ℂ) (x : Entry s d) : Matrix κ Unit ℂ :=
  Matrix.of fun j _ => R j (x.1 1, x.2 0)

/-- One polynomial per endpoint entry is shared by every occurrence in the
chain, independently of the station, word and tensor power. -/
theorem assignedEndpoints (L : Matrix (EndIndex s d) κ ℂ) (R : Matrix κ (EndIndex s d) ℂ)
    (b k : ℕ) (hl : ∀ i j, ‖L i j‖ ≤ 2^k) (hr : ∀ i j, ‖R i j‖ ≤ 2^k) :
    ∃ L' : Matrix (EndIndex s d) κ GaussianInt[X],
    ∃ R' : Matrix κ (EndIndex s d) GaussianInt[X],
      entryDegreeLE L' (b+k+1) ∧ entryDegreeLE R' (b+k+1) ∧
      (∀ i j, gaussianMass (L' i j) ≤ 2 * ((b+k+1 : ℕ) : ℝ)) ∧
      (∀ i j, gaussianMass (R' i j) ≤ 2 * ((b+k+1 : ℕ) : ℝ)) ∧
      ∀ x : Entry s d,
        ‖assignedLeft L x‖ ≤ Fintype.card κ * ((2 : ℝ)^k + 1/2^b) ∧
        ‖assignedCol R' b x‖ ≤ (2 : ℝ)^k + 1/2^b ∧
        (∀ i j, ‖assignedLeft L x i j - assignedRow L' b x i j‖ ≤ 1/2^b) ∧
        (∀ i j, ‖assignedRight R x i j - assignedCol R' b x i j‖ ≤ 1/2^b) := by
  classical
  choose l dl ml _ el using fun i j => gaussianApproximation _ b k (hl i j)
  choose r dr mr _ er using fun i j => gaussianApproximation _ b k (hr i j)
  refine ⟨Matrix.of l, Matrix.of r, dl, dr, ml, mr, ?_⟩
  intro x
  refine ⟨?_, ?_, fun _ j => el (x.1 2, x.2 1) j, fun i _ => er i (x.1 1, x.2 0)⟩
  · have h : ∀ i j, ‖assignedLeft L x i j - (0 : Matrix Unit κ ℂ) i j‖ ≤
        (2 : ℝ)^k + 1/2^b := by
      intro i j
      rw [Matrix.zero_apply, sub_zero]
      exact (hl (x.1 2, x.2 1) j).trans (le_add_of_nonneg_right (by positivity))
    simpa only [sub_zero] using entry_op_error (assignedLeft L x) 0
      ((2 : ℝ)^k + 1/2^b) (by positivity) h
  · have h : ∀ i j, ‖assignedCol (Matrix.of r) b x i j -
        (0 : Matrix κ Unit ℂ) i j‖ ≤ (2 : ℝ)^k + 1/2^b := by
      intro i j
      rw [Matrix.zero_apply, sub_zero]
      have ht := norm_add_le (assignedRight R x i j)
        (assignedCol (Matrix.of r) b x i j - assignedRight R x i j)
      rw [add_sub_cancel, norm_sub_rev] at ht
      exact ht.trans (add_le_add (hr i (x.1 1, x.2 0)) (er i (x.1 1, x.2 0)))
    simpa using entry_op_error (assignedCol (Matrix.of r) b x) 0
      ((2 : ℝ)^k + 1/2^b) (by positivity) h

end
end Q484.Tensor
