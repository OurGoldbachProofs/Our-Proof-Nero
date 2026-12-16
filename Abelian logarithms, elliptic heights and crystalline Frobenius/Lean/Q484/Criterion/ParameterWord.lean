import Q484.Criterion.ParameterLetter

namespace Q484.Criterion
open MvPolynomial NumberField
open scoped Classical
variable {I S F V : Type} [Field F] [Fintype I] [DecidableEq I]

theorem parameterWord_eval {J : Type} (s : Finset S) (p : J → S → MvPolynomial V F)
    (U : S → Matrix I I F) (R : Matrix I I F) (x : V → F) (word : List J) :
    (word.map (fun j => parameterLetter s (p j) U * R.map C)).prod.map (eval x) =
      (word.map (fun j => ∑ a ∈ s, eval x (p j a) • (U a * R))).prod := by
  rw [Q484.General.polynomial_word_eval]
  simp only [parameterLetter_correct, parameterLetter_eval]

theorem parameterLetter_mass [NumberField F] [Fintype V]
    (s : Finset S) (p : S → MvPolynomial V F)
    (U : S → Matrix I I F) (R : Matrix I I F) (τ : F →ₐ[ℚ] ℂ)
    {D : ℕ} (hd : ∀ a ∈ s, (p a).totalDegree ≤ D)
    {B M : ℝ} (hb : 0 ≤ B) (hm : 0 ≤ M)
    (hu : ∀ a ∈ s, ∀ i j, ‖τ ((U a * R) i j)‖ ≤ B)
    (hp : ∀ d, ∑ a ∈ s, ‖τ ((p a).coeff d)‖ ≤ M) (i j : I) :
    let q := (parameterLetter s p U * R.map C : Matrix I I (MvPolynomial V F)) i j
    q.totalDegree ≤ D ∧ ∑ e ∈ q.support, ‖τ (q.coeff e)‖ ≤
      ((D : ℝ) + 1)^Fintype.card V * (B*M) := by
  intro q
  have hq : q.totalDegree ≤ D := by
    unfold q
    rw [parameterLetter_correct]
    exact parameterLetter_degree _ _ _ hd i j
  have hcard : (q.support.card : ℝ) ≤ ((D : ℝ) + 1)^Fintype.card V := by
    exact_mod_cast Q484.Tensor.joint_support_card q hq
  refine ⟨hq,(Finset.sum_le_sum (s := q.support) (fun e _ =>
    parameterLetter_bound s p U R τ.toRingHom e hb hu (hp e) i j)).trans ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

end Q484.Criterion
