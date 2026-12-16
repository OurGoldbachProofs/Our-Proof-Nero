import Q484.General.MovingGlobal

namespace Q484.General
open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper MvPolynomial
open scoped Classical Kronecker
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

variable {V K : Type} [Field K]

private theorem moving_mul_degree {I : Type} [Fintype I]
    (A B : Matrix I I (MvPolynomial V K)) {a b : ℕ}
    (ha : ∀ i j, (A i j).totalDegree ≤ a) (hb : ∀ i j, (B i j).totalDegree ≤ b)
    (i j : I) : ((A * B) i j).totalDegree ≤ a+b := by
  rw [Matrix.mul_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro k _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (ha i k) (hb k j))

theorem movingSeries_degree {I : Type} [Fintype I] [DecidableEq I]
    (T : ℕ) (A : Matrix I I (MvPolynomial V K)) (D : ℕ)
    (ha : ∀ i j, (A i j).totalDegree ≤ D) (i j : I) :
    (movingSeries T A i j).totalDegree ≤ T*D := by
  have hp (n : ℕ) : ∀ i j, ((A ^ n) i j).totalDegree ≤ n*D := by
    induction n with
    | zero =>
      intro x y
      rw [pow_zero, Matrix.one_apply]
      split <;> simp
    | succ n ih =>
      rw [pow_succ, Nat.succ_mul]
      exact moving_mul_degree _ _ ih ha
  rw [movingSeries, Matrix.sum_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro n hn
  rw [Matrix.smul_apply, smul_eq_mul]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (hp n i j).trans (Nat.mul_le_mul_right _ (Finset.mem_range.mp hn).le)

theorem movingPhase_degree {σ : Type} [Fintype σ] [DecidableEq σ]
    (full : Finset σ) (m L : ℕ) (v : σ → MvPolynomial V K) (D : ℕ)
    (hv : ∀ i, (v i).totalDegree ≤ D) (a b : RetainedBox full m L) :
    (movingPhase full m L v a b).totalDegree ≤ D := by
  rw [movingPhase, Matrix.of_apply, Finset.sum_mul, coeff_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro i _
  rw [mul_assoc, coeff_C_mul, MvPolynomial.X, monomial_mul_monomial, coeff_monomial]
  split <;> simp [hv]

theorem movingJet_degree {σ G C₀ R α : Type} [Group G] [Fintype G]
    [DecidableEq G] [Fintype C₀] [Fintype σ] [DecidableEq σ]
    [Fintype R] [DecidableEq R] [Fintype α] {d : ℕ}
    (full : Finset σ) (m L J : ℕ) (v : α → σ → MvPolynomial V K)
    (w : α → R → List (Fin d)) (χ : C₀ → G →* Kˣ) (μ : RetainedBox full m L → C₀ → K)
    (D : ℕ) (hv : ∀ i j, (v i j).totalDegree ≤ D)
    (i j : (RetainedBox full m L × G) × (R → JetIndex d J)) :
    (movingJet full m L J v w χ μ i j).totalDegree ≤ (L + full.card*(m-1))*D := by
  unfold movingJet
  refine (moving_mul_degree _ _ (a := 0) (b := (L + full.card*(m-1))*D)
    (by intros; simp) (movingSeries_degree _ _ D ?_) i j).trans (by simp)
  intro x y
  rw [Matrix.sum_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro t _
  change (movingPhase full m L (v t) x.1.1 y.1.1 *
      (1 : Matrix G G (MvPolynomial V K)) x.1.2 y.1.2 *
      MvPolynomial.C (tensorJetWord K J (w t) x.2 y.2)).totalDegree ≤ D
  rw [Matrix.one_apply]
  split
  · rw [mul_one]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, add_zero]
    exact movingPhase_degree full m L (v t) D (hv t) _ _
  · simp

variable {α β σ G Ξ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ]
    [Group G] [Fintype G] [DecidableEq G] {d N : ℕ}

theorem movingBlocks_degree
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (m J J₀ : ℕ) (s : Ξ → ℤ)
    (w : ↥(allSelections α (β × Fin d)) → σ → MvPolynomial V K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N)
    (D : ℕ) (hd : ∀ i j, (w i j).totalDegree ≤ D) (l : Ξ)
    (i j : Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))) :
    (movingBlocks P₀ full m J J₀ s w χ ζ Q l i j).totalDegree ≤
      (J + full.card*(m-1))*D := by
  simp only [movingBlocks, Matrix.submatrix_apply,
    Matrix.blockDiagonal_apply, Prod.fst_swap, Prod.snd_swap]
  split
  · unfold movingGlobalJet
    apply movingJet_degree
    intro x y
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact hd x y
  · simp

end Q484.General
