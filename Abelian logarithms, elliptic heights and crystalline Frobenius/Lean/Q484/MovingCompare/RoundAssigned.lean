import Q484.MovingCompare.RoundSigned
import Q484.Spectral.AssignedRound

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Polynomial
open scoped Classical Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1500000

theorem roundOperator {α β : Type} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (C : ℝ) (hc : 0 ≤ C) (h : ∀ i j, ‖A i j‖ ≤ C) :
    ‖A‖ ≤ Fintype.card β * C := by
  simpa using entry_op_error A 0 C hc (fun i j => by simpa using h i j)

theorem roundOperator_pair {α β : Type} [Fintype α] [Fintype β]
    (A B : Matrix α β ℂ) (C r M : ℝ) (hc : 0 ≤ C) (hr : 0 ≤ r)
    (h : ∀ i j, ‖A i j‖ ≤ C) (he : ∀ i j, ‖A i j - B i j‖ ≤ r)
    (hm : (Fintype.card β : ℝ) * (C+r) ≤ M) :
    ‖A‖ ≤ M ∧ ‖B‖ ≤ M ∧ ∀ i j, ‖A i j - B i j‖ ≤ r := by
  refine ⟨(roundOperator A C hc h).trans
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr) (Nat.cast_nonneg _)).trans hm),
    (roundOperator B (C+r) (add_nonneg hc hr) ?_).trans hm, he⟩
  intro i j
  have ht := norm_add_le (A i j) (B i j - A i j)
  rw [show A i j + (B i j - A i j) = B i j by abel, norm_sub_rev (B i j)] at ht
  exact ht.trans (add_le_add (h i j) (he i j))

variable {A ρ : ℕ} {I H : Type} [Fintype I] [Fintype H] [DecidableEq I]

/-- One rounded copy of each main block is shared over the entire repeated
index. The correction remains a product through the original rank space. -/
theorem roundAssigned (c : Fin A → Matrix H H ℂ)
    (P : Matrix (Fin A × (I × H)) (Fin ρ) ℂ)
    (Q : Matrix (Fin ρ) (Fin A × (I × H)) ℂ)
    (b k : ℕ) (hc : ∀ i u v, ‖c i u v‖ ≤ 2^k)
    (hp : ∀ u i, ‖P u i‖ ≤ 2^k) (hq : ∀ i v, ‖Q i v‖ ≤ 2^k) :
    let ε := (1 : ℝ) / 2^b
    let B := (2 : ℝ)^k
    let D := b+k+1
    let C := 2*(D : ℝ)
    ∃ (c' : Fin A → Matrix H H GaussianInt[X])
      (P' : Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
      (Q' : Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X]),
      entryDegreeLE (assignedPolynomial c' P' Q') (D+D) ∧
      (∀ u v, gaussianMass (assignedPolynomial c' P' Q' u v) ≤ C+C + ρ * (C * C)) ∧
      ∀ u v, ‖(assignedBlocks (repeatedInput I c) + P * Q) u v -
        ((assignedPolynomial c' P' Q').map (gaussianEval gaussianPlus (b+b) 2)) u v‖ ≤
        ε + ρ * (ε * B + (B + ε) * ε) := by
  intro ε B D C
  choose c' h using fun i => roundMatrixDigits (c i) (b+b) k (hc i)
  obtain ⟨P', hP, mP, eP⟩ := roundMatrixDigits P b k hp
  obtain ⟨Q', hQ, mQ, eQ⟩ := roundMatrixDigits Q b k hq
  refine ⟨c', P', Q', assignedPolynomial_degree c' P' Q' D D ?_ hP hQ,
    assignedPolynomial_mass c' P' Q' (C+C) C C (by unfold C; positivity) ?_ mP mQ,
    assignedPolynomial_round c P Q c' P' Q' b b B ε (by unfold B; positivity)
      (by unfold ε; positivity) hp hq ?_ eP eQ⟩
  · intro i u v
    exact ((h i).1 u v).trans (by unfold D; omega)
  · intro i u v
    refine ((h i).2.1 u v).trans ?_
    unfold C D
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) k)]
  · intro i u v
    refine ((h i).2.2 u v).trans ?_
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_right b b))

end
end Q484.MovingCompare
