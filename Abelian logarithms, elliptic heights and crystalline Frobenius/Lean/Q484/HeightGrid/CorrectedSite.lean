import Q484.HeightGrid.SamplesContract
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Matrix
noncomputable section
variable {I J F : Type} [Field F] [CharZero F]
variable [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
  (σ : F →ₐ[ℚ] ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
  (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
  (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
  {L : ℕ} (x : MarkParam I J → Fin L)

def correctedSite (A : Word I J r → MvPolynomial (MarkParam I J) F) (y : MarkPower I J r) : ℂ :=
  ∑ w, σ (eval (fun i => gridNode F (x i)) (A w)) *
    tensorAction (2*r)
      (U.det⁻¹ • (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)⁻¹) y w

include hU in
theorem correctedSite_error (A : Word I J r → MvPolynomial (MarkParam I J) F)
    (y : MarkPower I J r) (radius : ℝ)
    (near : ‖gridTensor row col r U f a (some x) - y‖ ≤ radius) :
    ‖σ (eval (fun i => gridNode F (x i)) (contract row col r f a A)) -
      correctedSite row col r a σ U n hn Ω hτ x A y‖ ≤
    (∑ w, ‖σ (eval (fun i => gridNode F (x i)) (A w))‖) *
      (‖tensorAction (2*r)
        (U.det⁻¹ • (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)⁻¹)‖ * radius) := by
  rw [contract_complex_site row col r f a σ U n hn Ω hτ hU x, ← gridTensor_eq row col r U f a (some x),
    correctedSite, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro w _
  rw [← mul_sub, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let L₀ := tensorAction (2*r)
    (U.det⁻¹ • (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)⁻¹)
  let z := gridTensor row col r U f a (some x)
  change ‖(L₀ z - L₀ y) w‖ ≤ ‖L₀‖ * radius
  rw [← map_sub]
  exact (norm_le_pi_norm _ w).trans ((L₀.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left near (norm_nonneg _)))

end
end Q484.HeightGrid
