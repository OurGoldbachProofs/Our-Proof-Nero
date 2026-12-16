import Q484.General.MovingJet
import Q484.Smooth.JetOperatorNorm
import Q484.Smooth.JetOperatorDen

namespace Q484.PositiveSection
open Q484.General Q484.Smooth Q484.Compression MvPolynomial
open scoped Kronecker
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {σ R α K V : Type*} [Field K] [Fintype σ] [DecidableEq σ]
    [Fintype R] [DecidableEq R] [Fintype α] {d : ℕ}

theorem movingPhaseCoeff (full : Finset σ) (m L : ℕ) (v : σ → MvPolynomial V K)
    (a : V →₀ ℕ) (x y : RetainedBox full m L) :
    (movingPhase full m L v x y).coeff a =
      retainedPhaseK full m L (fun s => (v s).coeff a) x y := by
  simp only [movingPhase, retainedPhaseK, Matrix.of_apply, Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, coeff_C_mul, X, monomial_mul_monomial, coeff_monomial, one_mul]
  split <;> simp

variable (G : Type*) [DecidableEq G] (full : Finset σ) (m L J : ℕ)
    (v : α → σ → MvPolynomial V K) (w : α → R → List (Fin d)) (a : V →₀ ℕ)

theorem movingOperatorCoeff
    (x y : (RetainedBox full m L × G) × (R → JetIndex d J)) :
    ((∑ i, (movingPhase full m L (v i) ⊗ₖ (1 : Matrix G G (MvPolynomial V K))) ⊗ₖ
      (tensorJetWord K J (w i)).map MvPolynomial.C) x y).coeff a =
    (∑ i, (retainedPhaseK full m L (fun s => (v i s).coeff a) ⊗ₖ (1 : Matrix G G K)) ⊗ₖ
      tensorJetWord K J (w i)) x y := by
  rw [Matrix.sum_apply, Matrix.sum_apply, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (movingPhase full m L (v i) x.1.1 y.1.1 *
      (1 : Matrix G G (MvPolynomial V K)) x.1.2 y.1.2 *
      MvPolynomial.C (tensorJetWord K J (w i) x.2 y.2)).coeff a =
    retainedPhaseK full m L (fun s => (v i s).coeff a) x.1.1 y.1.1 *
      (1 : Matrix G G K) x.1.2 y.1.2 * tensorJetWord K J (w i) x.2 y.2
  rw [mul_comm _ (MvPolynomial.C _), coeff_C_mul, Matrix.one_apply, Matrix.one_apply]
  split <;> simp [movingPhaseCoeff, mul_comm]

theorem movingOperatorDen (c : K)
    (hv : ∀ i s, c * (v i s).coeff a ∈ (integralClosure ℤ K).toSubring)
    (x y : (RetainedBox full m L × G) × (R → JetIndex d J)) :
    c * ((∑ i, (movingPhase full m L (v i) ⊗ₖ (1 : Matrix G G (MvPolynomial V K))) ⊗ₖ
      (tensorJetWord K J (w i)).map MvPolynomial.C) x y).coeff a ∈
      (integralClosure ℤ K).toSubring := by
  rw [movingOperatorCoeff]
  exact jetOperatorDen G full m L J (fun i s => (v i s).coeff a) w c hv x y

theorem movingOperatorNorm [Fintype G] (τ : K →+* ℂ) {b : ℝ}
    (hb : 0 ≤ b) (hv : ∀ i s, ‖τ ((v i s).coeff a)‖ ≤ b)
    (hw : ∀ i r, (w i r).length ≤ 1)
    (y : (RetainedBox full m L × G) × (R → JetIndex d J)) :
    ∑ x, ‖τ (((∑ i, (movingPhase full m L (v i) ⊗ₖ (1 : Matrix G G (MvPolynomial V K))) ⊗ₖ
      (tensorJetWord K J (w i)).map MvPolynomial.C) x y).coeff a)‖ ≤
      Fintype.card α * (Fintype.card σ : ℝ) * b * (1 + J : ℝ)^Fintype.card R := by
  simp only [movingOperatorCoeff]
  exact jet_operator_norm τ full m L (fun i s => (v i s).coeff a) w hb hv hw y

end Q484.PositiveSection
#print axioms Q484.PositiveSection.movingOperatorNorm
#print axioms Q484.PositiveSection.movingOperatorDen
