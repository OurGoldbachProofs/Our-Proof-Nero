import Q484.Readout.JetSample
import Q484.Readout.JetTensor

namespace Q484.Readout
open Q484.Main Q484.Criterion MvPolynomial Matrix
noncomputable section

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]

theorem jetDirection_cast (ι K : Type) [DecidableEq ι] [Field K] [CharZero K] :
    (fun j => (jetDirection ι ℚ j : K)) = jetDirection ι K := by
  funext j
  rcases j with (_ | i | ij)
  · exact Rat.cast_one
  · exact Rat.cast_zero
  · change (((1 : Matrix ι ι ℚ) ij.1 ij.2 : ℚ) : K) = (1 : Matrix ι ι K) ij.1 ij.2
    simp [Matrix.one_apply, apply_ite]

theorem jetTensor_evaluate (k : ℕ) (a : ι → ℤ) (f : MvPolynomial ι ℚ) (z : ι → K) :
    (fun w => aeval z (jetTensor k (fun i => (a i : ℚ)) (jetDirection ι ℚ) f w)) =
      polyH k (pureCoordinates k) (jetMatrix z) (jetMatrix (fun i => (a i : K)))
        (jetDirection ι K) (aeval z f) (aeval (fun i => (a i : K)) f) := by
  funext w
  rw [aeval_jetTensor, jetDirection_cast]
  simp only [Rat.cast_intCast]

theorem jetTensor_true (k : ℕ) (a : ι → ℤ) (f : MvPolynomial ι ℚ) (z : ι → K)
    (hf : aeval z f = 0) :
    (fun w => aeval z (jetTensor k (fun i => (a i : ℚ)) (jetDirection ι ℚ) f w)) =
      pureCoordinates k (jetDirection ι K) := by
  rw [jetTensor_evaluate]
  exact polyH_true _ _ _ _ _ _ _ (jetMatrix_det z) hf

theorem jetTensor_transport (k : ℕ) (τ : ℂ) (Ω : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) (U : Matrix ι ι ℂ)
    (hU : ∀ x, U *ᵥ x = τ • Ω.symm x) (a : ι → ℤ) (f : MvPolynomial ι ℚ) (z : ι → ℂ) :
    tensorAction k (τ • jetIncrementMatrix Ω z)
      (fun w => aeval z (jetTensor k (fun i => (a i : ℚ)) (jetDirection ι ℚ) f w)) =
      sample k τ U z - (aeval z f / aeval (fun i => (a i : ℂ)) f) •
        sample k τ U (fun i => (a i : ℂ)) := by
  rw [jetTensor_evaluate]
  exact jet_sample_normalized k τ Ω U hU z _ _ _

end
end Q484.Readout
