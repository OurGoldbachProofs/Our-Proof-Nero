import Q484.Smooth.JetLetter

noncomputable section
namespace Q484.General
open Q484.Smooth Q484.Compression MvPolynomial
open scoped Kronecker
variable {σ G C R α K V : Type*} [Field K] [Group G] [Fintype G]
    [DecidableEq G] [Fintype C] [Fintype σ] [DecidableEq σ]
    [Fintype R] [DecidableEq R] [Fintype α] {d : ℕ}

def movingPhase (full : Finset σ) (m L : ℕ) (v : σ → MvPolynomial V K) :
    Matrix (RetainedBox full m L) (RetainedBox full m L) (MvPolynomial V K) :=
  Matrix.of fun a b =>
    ((∑ i, MvPolynomial.C (v i) * X i) * monomial b.val.val 1).coeff a.val.val

theorem movingPhase_eval (full : Finset σ) (m L : ℕ) (v : σ → MvPolynomial V K)
    (y : V → K) :
    (movingPhase full m L v).map (eval y) =
      retainedPhaseK full m L (fun i => eval y (v i)) := by
  ext a b : 1
  simp only [movingPhase, Matrix.map_apply, Matrix.of_apply, retainedPhaseK]
  rw [← MvPolynomial.coeff_map]
  simp

def movingSeries {I : Type*} [Fintype I] [DecidableEq I] (T : ℕ)
    (M : Matrix I I (MvPolynomial V K)) :=
  ∑ n ∈ Finset.range T, (MvPolynomial.C ((n.factorial : K)⁻¹) : MvPolynomial V K) • M ^ n

theorem movingSeries_eval {I : Type*} [Fintype I] [DecidableEq I] (T : ℕ)
    (M : Matrix I I (MvPolynomial V K)) (y : V → K) :
    (movingSeries T M).map (eval y) = jetSeriesK T (M.map (eval y)) := by
  change (eval y).mapMatrix (movingSeries T M) = _
  rw [movingSeries, jetSeriesK, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hp : (M ^ n).map (eval y) = M.map (eval y) ^ n := map_pow (eval y).mapMatrix M n
  change ((MvPolynomial.C ((n.factorial : K)⁻¹) : MvPolynomial V K) • M ^ n).map (eval y) = _
  rw [← hp]
  ext i j : 1
  simp

variable (full : Finset σ) (m L J : ℕ) (v : α → σ → MvPolynomial V K)
    (w : α → R → List (Fin d)) (χ : C → G →* Kˣ) (μ : RetainedBox full m L → C → K)

def movingJet :=
  (finiteJetK (R → JetIndex d J) (fun a => jetFourierPhase χ (μ a))).map (MvPolynomial.C (σ := V)) *
    movingSeries (L + full.card * (m-1))
      (∑ i, (movingPhase full m L (v i) ⊗ₖ (1 : Matrix G G (MvPolynomial V K))) ⊗ₖ
        (tensorJetWord K J (w i)).map (MvPolynomial.C (σ := V)))

set_option maxHeartbeats 1800000 in
theorem movingJet_eval (y : V → K) :
    (movingJet full m L J v w χ μ).map (eval y) =
      jetLetter full m L J (fun i j => eval y (v i j)) w χ μ := by
  let A := finiteJetK (R → JetIndex d J) (fun a => jetFourierPhase χ (μ a))
  let B := ∑ i, (movingPhase full m L (v i) ⊗ₖ (1 : Matrix G G (MvPolynomial V K))) ⊗ₖ
        (tensorJetWord K J (w i)).map (MvPolynomial.C (σ := V))
  have ha : (A.map (MvPolynomial.C (σ := V))).map (eval y) = A := by ext i j : 1; simp
  have hb : B.map (eval y) = ∑ i,
      (retainedPhaseK full m L (fun j => eval y (v i j)) ⊗ₖ (1 : Matrix G G K)) ⊗ₖ
        tensorJetWord K J (w i) := by
    ext a b : 1
    simp only [B, Matrix.map_apply, Matrix.sum_apply, Matrix.kronecker_apply,
      map_sum, map_mul, eval_C, ← movingPhase_eval full m L _ y]
    simp [Matrix.one_apply, apply_ite (eval y)]
  change (eval y).mapMatrix (A.map (MvPolynomial.C (σ := V)) * movingSeries (L + full.card * (m-1)) B) = _
  rw [map_mul]
  change (A.map (MvPolynomial.C (σ := V))).map (eval y) *
    (movingSeries (L + full.card * (m-1)) B).map (eval y) = _
  rw [ha, movingSeries_eval, hb]
  rfl

end Q484.General
