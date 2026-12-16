import Q484.HeightGrid.ArchBudget

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Matrix
noncomputable section

variable {F V I J X Y : Type} [Field F] [CharZero F]
  [Finite I] [Fintype J] [DecidableEq J]
  [Fintype (Col I J)] [DecidableEq (Col I J)]
  (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
  (U : Matrix (Fin 2) (Fin 2) ℂ)
  [Fintype X] [Fintype Y] [Fintype (F →ₐ[ℚ] ℂ)]
  (s : Finset V) (P : V → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)

theorem arch_estimates (L : ℕ) (hL : 1 ≤ L) (b : ℕ)
    (hp : ∀ v ∈ s, ∀ i j w, (P v i j w).totalDegree ≤ b)
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (t : ℕ) (radius η badCost nearCost : ℝ) (hr : 0 ≤ radius)
    (hnear : jetBudget r s P L b *
      ((Fintype.card (Col I J) : ℝ)^(2*r) * (frameBudget row col U L)^(2*r) * radius) ≤ η)
    (hbad : ((Finset.univ.filter (fun σ => ¬ good σ)).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
        (archBudget row col r f a s P L b) ^ t) ≤ badCost)
    (htotal : ((Finset.univ.filter good).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
        (t * η * (archBudget row col r f a s P L b + 1) ^ t)) ≤ nearCost) :
    ∀ v ∈ s,
      (∀ σ ∈ Finset.univ.filter good, ∀ i j,
        (∑ w, nodeMass σ L (P v i j w)) *
          ((Fintype.card (Col I J) : ℝ)^(2*r) * (frameBudget row col U L)^(2*r) * radius) ≤ η) ∧
      (∑ _σ ∈ Finset.univ.filter (fun j => ¬ good j),
        Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
          (archBudget row col r f a s P L b) ^ t) ≤ badCost ∧
      (∑ _σ ∈ Finset.univ.filter good,
        Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
          (t * η * (archBudget row col r f a s P L b + 1) ^ t)) ≤ nearCost := by
  intro v hv
  refine ⟨?_, ?_, ?_⟩
  · intro σ _ i j
    have hf := frameBudget_nonneg row col U L
    refine le_trans ?_ hnear
    exact mul_le_mul_of_nonneg_right (jetBudget_bound r s P L hL b hp v hv σ i j) (by positivity)
  · simpa only [Finset.sum_const, nsmul_eq_mul] using hbad
  · simpa only [Finset.sum_const, nsmul_eq_mul] using htotal

end
end Q484.HeightGrid

