import Q484.Tensor.AssignedChain
import Q484.Spectral.AssignedRound
import Q484.Spectral.GaussianDigits

namespace Q484.Tensor
open Q484.Spectral Polynomial
open scoped Matrix.Norms.Operator
noncomputable section

variable {s A ρ : ℕ} {I H : Type} [DecidableEq I] [Fintype I] [Fintype H]

def assignedDigitError (ρ b k : ℕ) : ℝ :=
  let ε := (1 : ℝ) / 2 ^ b
  ε + ρ * (ε * 2^k + (2^k + ε) * ε)

def assignedDigitMass (ρ b k : ℕ) : ℝ :=
  2 * ((b+b+k+1 : ℕ) : ℝ) +
    ρ * ((2 * ((b+k+1 : ℕ) : ℝ)) * (2 * ((b+k+1 : ℕ) : ℝ)))

def assignedComplex (c : Fin s → Fin 2 → Fin A → Matrix H H ℂ)
    (P : Fin s → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) ℂ)
    (Q : Fin s → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) ℂ)
    (w : Fin s → Fin 2) (n : ℕ) :=
  assignedBlocks (repeatedInput I (stationAtBit c w n)) + stationAtBit P w n * stationAtBit Q w n

private theorem assignedDigitNorm {J : Type} [Fintype J] (U V : Matrix J J ℂ)
    (r B : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ B)
    (hu : ∀ i j, ‖U i j‖ ≤ B) (he : ∀ i j, ‖U i j - V i j‖ ≤ r) :
    ‖U‖ ≤ Fintype.card J * (B+r) ∧ ‖V‖ ≤ Fintype.card J * (B+r) := by
  have h : ‖U‖ ≤ Fintype.card J * B := by
    simpa using entry_op_error U 0 B hb (by simpa using hu)
  constructor
  · exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr) (by positivity))
  · rw [mul_add]
    have ht := norm_add_le U (V - U)
    rw [add_sub_cancel, norm_sub_rev] at ht
    exact ht.trans (add_le_add h (entry_op_error U V r hr he))

set_option maxHeartbeats 2500000 in
theorem assignedDigits (c : Fin s → Fin 2 → Fin A → Matrix H H ℂ)
    (P : Fin s → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) ℂ)
    (Q : Fin s → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) ℂ)
    (b k : ℕ) (hc : ∀ i j a u v, ‖c i j a u v‖ ≤ 2^k)
    (hp : ∀ i j u v, ‖P i j u v‖ ≤ 2^k) (hq : ∀ i j u v, ‖Q i j u v‖ ≤ 2^k) :
    ∃ c' : Fin s → Fin 2 → Fin A → Matrix H H GaussianInt[X],
    ∃ P' : Fin s → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X],
    ∃ Q' : Fin s → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X],
    ∀ w n, n < s →
      let U := assignedComplex c P Q w n
      let S := assignedStation c' P' Q' w n
      let V := S.map (gaussianEval gaussianPlus (b+b) 2)
      let M := (Fintype.card (Fin A × (I × H)) : ℝ) *
        (2^k + ρ * ((2:ℝ)^k * 2^k) + assignedDigitError ρ b k)
      ‖U‖ ≤ M ∧ ‖V‖ ≤ M ∧
      (∀ u v, ‖U u v - V u v‖ ≤ assignedDigitError ρ b k) ∧
      entryDegreeLE S ((b+k+1)+(b+k+1)) ∧
      ∀ u v, gaussianMass (S u v) ≤ assignedDigitMass ρ b k := by
  classical
  choose C dc mc _ ec using fun i j a u v => gaussianApproximation _ (b+b) k (hc i j a u v)
  choose R dr mr _ er using fun i j u v => gaussianApproximation _ b k (hp i j u v)
  choose T dt mt _ et using fun i j u v => gaussianApproximation _ b k (hq i j u v)
  refine ⟨fun i j a => Matrix.of (C i j a), fun i j => Matrix.of (R i j),
    fun i j => Matrix.of (T i j), ?_⟩
  intro w n hn
  let i : Fin s := ⟨n, hn⟩
  change n < s at hn
  simp only [assignedComplex, assignedStation, stationAtBit, dif_pos hn]
  have hc' : ∀ a u v, ‖c i (w i) a u v -
      gaussianEval gaussianPlus (b+b) 2 (C i (w i) a u v)‖ ≤ 1/2^b := by
    intro a u v
    exact (ec i (w i) a u v).trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right b b)))
  have he := assignedPolynomial_round (c i (w i)) (P i (w i)) (Q i (w i))
    (fun a => Matrix.of (C i (w i) a)) (Matrix.of (R i (w i))) (Matrix.of (T i (w i)))
    b b (2^k) (1/2^b) (by positivity) (by positivity) (hp i (w i)) (hq i (w i))
    hc' (er i (w i)) (et i (w i))
  have hnorm := assignedDigitNorm _ _ (assignedDigitError ρ b k)
    (2^k + ρ * ((2:ℝ)^k * 2^k)) (by unfold assignedDigitError; dsimp; positivity)
    (by positivity) (by
      intro u v
      rw [Matrix.add_apply]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · by_cases h : u.1 = v.1 <;> by_cases g : u.2.1 = v.2.1 <;>
          simp [assignedBlocks, repeatedInput, Matrix.kronecker, Matrix.kroneckerMap,
            Matrix.one_apply, h, g, hc, show (0:ℝ) ≤ 2^k by positivity]
      · rw [Matrix.mul_apply]
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _j : Fin ρ, (2:ℝ)^k * 2^k := by
            apply Finset.sum_le_sum
            intro j _
            rw [norm_mul]
            exact mul_le_mul (hp _ _ _ _) (hq _ _ _ _) (norm_nonneg _) (by positivity)
          _ = _ := by simp [nsmul_eq_mul]) he
  refine ⟨hnorm.1, hnorm.2, he, ?_, ?_⟩
  · exact assignedPolynomial_degree _ _ _ _ _
      (fun a u v => (dc i (w i) a u v).trans (by omega)) (dr i (w i)) (dt i (w i))
  · exact assignedPolynomial_mass _ _ _ _ _ _ (by positivity)
      (mc i (w i)) (mr i (w i)) (mt i (w i))

end
end Q484.Tensor
