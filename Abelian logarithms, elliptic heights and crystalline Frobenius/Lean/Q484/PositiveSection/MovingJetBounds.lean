import Q484.PositiveSection.MovingColumn
import Q484.PositiveSection.MovingOperator
import Q484.PositiveSection.MovingSeriesDen
import Q484.PositiveSection.MovingSeriesNorm
import Q484.PositiveSection.MovingFourierDen
import Q484.Smooth.JetFourierNorm

namespace Q484.PositiveSection
open Q484.General Q484.Smooth Q484.Compression MvPolynomial NumberField
open scoped Classical Kronecker
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem movingJetBounds {σ G C R α K V : Type} [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] [Fintype C] [Fintype σ] [DecidableEq σ]
    [Fintype R] [DecidableEq R] [Fintype α] [Fintype V] {d : ℕ}
    (full : Finset σ) (m L J : ℕ) (v : α → σ → MvPolynomial V K)
    (w : α → R → List (Fin d)) (χ : C → G →* Kˣ) (μ : RetainedBox full m L → C → K)
    (hμ : ∀ a b, ∃ n : ℕ, n ≠ 0 ∧ μ a b ^ n = 1) (hc : Fintype.card C ≤ Fintype.card G)
    (c D : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hden : ∀ i j a, (c : K) * (v i j).coeff a ∈ (integralClosure ℤ K).toSubring)
    (hd : ∀ i j, (v i j).totalDegree ≤ D)
    (hv : ∀ (τ : K →+* ℂ) i j a, ‖τ ((v i j).coeff a)‖ ≤ b)
    (hw : ∀ i r, (w i r).length ≤ 1) :
    let T := L + full.card * (m-1)
    let P := movingJet full m L J v w χ μ
    (∀ i j a, IdealClears (Ideal.span {((Fintype.card G * (c^T * T.factorial) : ℕ) : 𝓞 K)})
      ((P i j).coeff a)) ∧
    (∀ (τ : K →+* ℂ) i j, simplexMass (MvPolynomial.map τ (P i j)) ≤
      (1 + ((D:ℝ)+1)^Fintype.card V * (Fintype.card α * (Fintype.card σ : ℝ) *
        b * (1 + J : ℝ)^Fintype.card R)) ^ T) := by
  intro T P
  let A := ∑ i, (movingPhase full m L (v i) ⊗ₖ (1 : Matrix G G (MvPolynomial V K))) ⊗ₖ
        (tensorJetWord K J (w i)).map MvPolynomial.C
  constructor
  · exact movingFourierDen χ μ hμ (movingSeries T A) _
      (movingSeriesDen T A c (fun i j a => movingOperatorDen G full m L J v w a (c : K)
        (fun t s => hden t s a) i j))
  intro τ
  refine movingSeriesNorm τ T A _ (by positivity) ?_ (finiteJetK_norm τ χ μ hμ hc)
  intro y
  refine movingColumn τ (fun x => A x y) D (by positivity)
    (fun a => movingOperatorNorm G full m L J v w a τ hb (fun t s => hv τ t s a) hw y) ?_
  intro a j hj
  have hz (t s) : ‖τ ((v t s).coeff a)‖ ≤ 0 := by
    have hz' : (v t s).coeff a = 0 := by
      by_contra hn
      exact hj.not_ge ((monomial_le_degreeOf j (mem_support_iff.mpr hn)).trans
        ((degreeOf_le_totalDegree _ _).trans (hd t s)))
    rw [hz', map_zero, norm_zero]
  simpa only [mul_zero,zero_mul] using
    movingOperatorNorm G full m L J v w a τ (le_refl 0) hz hw y

#print axioms movingJetBounds
end Q484.PositiveSection
