import Q484.General.MovingJet

namespace Q484.General
open Q484.Smooth Q484.Compression MvPolynomial
open scoped Kronecker
variable {σ G C R α K V F : Type*} [Field K] [Field F] [Group G] [Fintype G]
    [DecidableEq G] [Fintype C] [Fintype σ] [DecidableEq σ]
    [Fintype R] [DecidableEq R] [Fintype α] {d : ℕ}

theorem movingPhase_eval₂ (full : Finset σ) (m L : ℕ) (v : σ → MvPolynomial V K)
    (τ : K →+* F) (x : V → F) (v₀ : σ → K)
    (h : ∀ j, eval₂ τ x (v j) = τ (v₀ j)) :
    (movingPhase full m L v).map (eval₂Hom τ x) =
      (retainedPhaseK full m L v₀).map τ := by
  ext a b : 1
  simp only [movingPhase, Matrix.map_apply, Matrix.of_apply, retainedPhaseK]
  rw [← MvPolynomial.coeff_map, ← MvPolynomial.coeff_map]
  simp [h]

theorem movingSeries_eval₂ {I : Type*} [Fintype I] [DecidableEq I] (T : ℕ)
    (M : Matrix I I (MvPolynomial V K)) (τ : K →+* F) (x : V → F)
    (M₀ : Matrix I I K) (h : M.map (eval₂Hom τ x) = M₀.map τ) :
    (movingSeries T M).map (eval₂Hom τ x) = (jetSeriesK T M₀).map τ := by
  change (eval₂Hom τ x).mapMatrix (movingSeries T M) = τ.mapMatrix (jetSeriesK T M₀)
  rw [movingSeries, jetSeriesK, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hp : (M ^ n).map (eval₂Hom τ x) = (M₀ ^ n).map τ := by
    change (eval₂Hom τ x).mapMatrix (M ^ n) = τ.mapMatrix (M₀ ^ n)
    rw [map_pow, map_pow]
    exact congrArg (· ^ n) h
  change ((MvPolynomial.C ((n.factorial : K)⁻¹) : MvPolynomial V K) • M ^ n).map (eval₂Hom τ x) =
    ((n.factorial : K)⁻¹ • M₀ ^ n).map τ
  ext i j : 1
  have he := congrArg (fun A : Matrix I I F => A i j) hp
  simp only [Matrix.map_apply] at he
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, eval₂Hom_C, he]

set_option maxHeartbeats 2000000 in
theorem movingJet_eval₂ (full : Finset σ) (m L J : ℕ) (v : α → σ → MvPolynomial V K)
    (w : α → R → List (Fin d)) (χ : C → G →* Kˣ) (μ : RetainedBox full m L → C → K)
    (τ : K →+* F) (x : V → F) (v₀ : α → σ → K)
    (h : ∀ i j, eval₂ τ x (v i j) = τ (v₀ i j)) :
    (movingJet full m L J v w χ μ).map (eval₂Hom τ x) =
      (jetLetter full m L J v₀ w χ μ).map τ := by
  let A := finiteJetK (R → JetIndex d J) (fun a => jetFourierPhase χ (μ a))
  let B := ∑ i, (movingPhase full m L (v i) ⊗ₖ (1 : Matrix G G (MvPolynomial V K))) ⊗ₖ
        (tensorJetWord K J (w i)).map (MvPolynomial.C (σ := V))
  let B₀ := ∑ i, (retainedPhaseK full m L (v₀ i) ⊗ₖ (1 : Matrix G G K)) ⊗ₖ
        tensorJetWord K J (w i)
  have ha : (A.map (MvPolynomial.C (σ := V))).map (eval₂Hom τ x) = A.map τ := by ext i j : 1; simp
  have hb : B.map (eval₂Hom τ x) = B₀.map τ := by
    ext a b : 1
    simp only [B, B₀, Matrix.map_apply, Matrix.sum_apply, Matrix.kronecker_apply,
      map_sum, map_mul, eval₂Hom_C]
    apply Finset.sum_congr rfl
    intro i _
    have he := movingPhase_eval₂ full m L (v i) τ x (v₀ i) (h i)
    have hh := congrArg (fun M => M a.1.1 b.1.1) he
    simp only [Matrix.map_apply] at hh
    change (eval₂Hom τ x) (movingPhase full m L (v i) a.1.1 b.1.1 *
        (1 : Matrix G G (MvPolynomial V K)) a.1.2 b.1.2 *
        MvPolynomial.C (tensorJetWord K J (w i) a.2 b.2)) =
      τ (retainedPhaseK full m L (v₀ i) a.1.1 b.1.1 *
        (1 : Matrix G G K) a.1.2 b.1.2 * tensorJetWord K J (w i) a.2 b.2)
    simp only [map_mul, hh, eval₂Hom_C]
    by_cases heq : a.1.2 = b.1.2 <;> simp [Matrix.one_apply, heq]
  let T := L + full.card * (m-1)
  change (eval₂Hom τ x).mapMatrix (A.map (MvPolynomial.C (σ := V)) * movingSeries T B) =
    τ.mapMatrix (A * jetSeriesK T B₀)
  rw [map_mul, map_mul]
  exact congrArg₂ (· * ·) ha (movingSeries_eval₂ T B τ x B₀ hb)

end Q484.General
