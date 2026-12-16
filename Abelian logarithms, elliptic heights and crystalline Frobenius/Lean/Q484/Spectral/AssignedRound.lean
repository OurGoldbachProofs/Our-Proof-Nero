import Q484.Spectral.AssignedPolynomial
import Q484.Spectral.PolynomialStepRound
import Q484.Spectral.PolynomialStepMass
import Q484.Spectral.EntryRound

namespace Q484.Spectral
open Polynomial
open scoped Classical Matrix.Norms.Operator

variable {A ρ : ℕ} {I H : Type} [DecidableEq I]

theorem assignedPolynomial_mass (c : Fin A → Matrix H H GaussianInt[X])
    (P : Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
    (Q : Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])
    (a b e : ℝ) (ha : 0 ≤ a) (hc : ∀ j i k, gaussianMass (c j i k) ≤ a)
    (hp : ∀ i j, gaussianMass (P i j) ≤ b) (hq : ∀ i j, gaussianMass (Q i j) ≤ e)
    (u v : Fin A × (I × H)) :
    gaussianMass (assignedPolynomial c P Q u v) ≤ a + ρ * (b * e) := by
  unfold assignedPolynomial
  rw [Matrix.of_apply]
  refine (gaussianMass_add _ _).trans (add_le_add ?_ ?_)
  · split
    · exact hc _ _ _
    · simpa [gaussianMass] using ha
  · simpa only [Fintype.card_fin] using gaussianMass_matrix P Q b e hp hq u v

variable [Fintype I] [Fintype H]

theorem assignedPolynomial_round (c : Fin A → Matrix H H ℂ)
    (P : Matrix (Fin A × (I × H)) (Fin ρ) ℂ)
    (Q : Matrix (Fin ρ) (Fin A × (I × H)) ℂ)
    (c' : Fin A → Matrix H H GaussianInt[X])
    (P' : Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
    (Q' : Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])
    (l m : ℕ) (B ε : ℝ) (hb : 0 ≤ B) (he : 0 ≤ ε)
    (hp : ∀ u i, ‖P u i‖ ≤ B) (hq : ∀ i v, ‖Q i v‖ ≤ B)
    (hc' : ∀ j i k, ‖c j i k - gaussianEval gaussianPlus (l+m) 2 (c' j i k)‖ ≤ ε)
    (hp' : ∀ u i, ‖P u i - gaussianEval gaussianPlus l 2 (P' u i)‖ ≤ ε)
    (hq' : ∀ i v, ‖Q i v - gaussianEval gaussianPlus m 2 (Q' i v)‖ ≤ ε)
    (u v : Fin A × (I × H)) :
    ‖(assignedBlocks (repeatedInput I c) + P * Q) u v -
      ((assignedPolynomial c' P' Q').map (gaussianEval gaussianPlus (l+m) 2)) u v‖ ≤
      ε + ρ * (ε * B + (B + ε) * ε) := by
  rw [(assignedPolynomial_eval c' P' Q' gaussianPlus l m 2 (by norm_num)).1,
    gaussianMatrix_mul gaussianPlus l m 2 (by norm_num), Matrix.add_apply,
    Matrix.add_apply, add_sub_add_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_
    (rectangular_round P _ Q _ B ε hb he hp hq hp' hq' u v))
  by_cases h : u.1 = v.1 <;> by_cases h' : u.2.1 = v.2.1 <;>
    simp [assignedBlocks, repeatedInput, Matrix.kronecker, Matrix.kroneckerMap,
      Matrix.one_apply, h, h', he, hc']

/- Budget for both hwidth and hunit of entryRound_weighted_power.
Use b fractional bits on each factor and 2*b on the main block. -/
theorem assignedRound_budget (width ρ bits b : ℕ) (B : ℝ) (hb : 0 ≤ B)
    (h : ((width : ℝ) + 1) * (1 + ρ * (2 * B + 1)) * 2 ^ bits ≤ (2 : ℝ) ^ b) :
    let ε := (1 : ℝ) / 2 ^ b
    let r := ε + ρ * (ε * B + (B + ε) * ε)
    0 ≤ r ∧ width * r ≤ (2 : ℝ) ^ (-(bits : ℝ)) ∧ r ≤ (2 : ℝ) ^ (-(bits : ℝ)) := by
  intro ε r
  have he : 0 ≤ ε := by unfold ε; positivity
  have he1 : ε ≤ 1 := by
    unfold ε
    rw [div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by norm_num)
  have hr : 0 ≤ r := by unfold r; positivity
  have hbound : r ≤ (1 + ρ * (2 * B + 1)) * ε := by
    unfold r
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he1 he)
      (Nat.cast_nonneg (α := ℝ) ρ)
    linarith only [h1]
  have hw : ((width : ℝ) + 1) * r ≤ (2 : ℝ) ^ (-(bits : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (width : ℝ) + 1)).trans ?_
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← one_div]
    unfold ε
    rw [← mul_assoc, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul]
    exact h
  rw [add_mul, one_mul] at hw
  exact ⟨hr, (le_add_of_nonneg_right hr).trans hw,
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hr)).trans hw⟩

end Q484.Spectral
