import Q484.HeightGrid.ArchFactors
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Matrix
noncomputable section
variable {F V I J X Y : Type} [Field F] [CharZero F]

variable [Finite I] [Fintype J] [DecidableEq J]
  [Fintype (Col I J)] [DecidableEq (Col I J)]
  (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
  (U : Matrix (Fin 2) (Fin 2) ℂ)
  [Fintype X] [Fintype Y] [Fintype (F →ₐ[ℚ] ℂ)]
  (s : Finset V) (P : V → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)


set_option maxHeartbeats 1800000 in
theorem archBudget_bound (L : ℕ) (hL : 1 ≤ L) (b : ℕ)
    (hp : ∀ v ∈ s, ∀ i j w, (P v i j w).totalDegree ≤ b)
    (v : V) (hv : v ∈ s) (σ : F →ₐ[ℚ] ℂ) (i : X) (j : Y) :
    ∑ w, nodeMass σ L (P v i j w) * nodeMass σ L (coefficients row col r f a F w) ≤
      archBudget row col r f a s P L b := by
  let m : (F →ₐ[ℚ] ℂ) × Word I J r → ℝ := fun p =>
    nodeMass p.1 1 (coefficients row col r f a F p.2)
  let D := globalMass Finset.univ m * (L : ℝ) ^ fixedDegree row col r f a
  have hn : 0 ≤ (L : ℝ) ^ fixedDegree row col r f a := by positivity
  have hc (w : Word I J r) : nodeMass σ L (coefficients row col r f a F w) ≤ D := by
    have h : m (σ,w) ≤ globalMass Finset.univ m := globalMass_le_max m (Finset.mem_univ (σ,w))
    exact (nodeMass_scale σ L hL (coefficients row col r f a F w)
      (fixedMassDegree row col r f a F w)).trans (mul_le_mul_of_nonneg_right h hn)
  exact massProductBound (fun w => nodeMass σ L (P v i j w))
    (fun w => nodeMass σ L (coefficients row col r f a F w)) (jetBudget r s P L b) D
    (fun w => nodeMass_pos₀ σ L (P v i j w)) hc (jetBudget_bound r s P L hL b hp v hv σ i j)
    (mul_nonneg (globalMass_nonneg Finset.univ m) hn)

end
end Q484.HeightGrid
