import Q484.Smooth.JetCoefficients
import Q484.Smooth.TensorJet

namespace Q484.Smooth
open Q484.Compression MvPolynomial
open scoped Kronecker

variable {σ B R α K : Type*} [Field K] [Fintype σ] [DecidableEq σ]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype α]
  {d J : ℕ}

private lemma sparse_column {A : Type*} [Fintype A] (f : A → ℂ)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, ‖f i‖ ≤ b)
    (hu : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) :
    ∑ i, ‖f i‖ ≤ b := by
  classical
  by_cases he : ∃ i, f i ≠ 0
  · obtain ⟨i, hi⟩ := he
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact h i
    · intro j _ hj
      rw [show f j = 0 from Classical.byContradiction fun hj' => hj (hu j i hj' hi), norm_zero]
  · push Not at he
    simpa [he] using hb

private lemma jet_one_bound (τ : K →+* ℂ) (l : List (Fin d)) (hl : l.length ≤ 1)
    (y : JetIndex d J) :
    ∑ x, ‖τ ((l.map (jetPartial K J)).prod x y)‖ ≤ 1 + (J : ℝ) := by
  cases l with
  | nil =>
    simp [Matrix.one_apply, apply_ite]
  | cons k l =>
    have he : l = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at hl; omega)
    subst l
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      jetPartial, Matrix.of_apply]
    apply sparse_column _ (by positivity)
    · intro i
      have h : y.val k ≤ J := (Finset.single_le_sum (f := y.val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans y.property.le
      split
      · rw [map_natCast, Complex.norm_natCast]
        exact (show (y.val k : ℝ) ≤ J by exact_mod_cast h).trans (by linarith)
      · simp <;> positivity
    · intro i j hi hj
      have h1 : y.val = jetRaise i.val k := by by_contra h; simp [h] at hi
      have h2 : y.val = jetRaise j.val k := by by_contra h; simp [h] at hj
      exact Subtype.ext (funext fun r => Nat.add_right_cancel
        (show i.val r + (if r = k then 1 else 0) = j.val r + (if r = k then 1 else 0)
          from congrFun (h1.symm.trans h2) r))

private lemma phase_col_bound (τ : K →+* ℂ) (full : Finset σ) (m L : ℕ)
    (v : σ → K) {b : ℝ} (hb : 0 ≤ b) (hv : ∀ j, ‖τ (v j)‖ ≤ b)
    (y : RetainedBox full m L) :
    ∑ x, ‖τ (retainedPhaseK full m L v x y)‖ ≤ Fintype.card σ * b := by
  classical
  simp only [retainedPhaseK, Matrix.of_apply, Finset.sum_mul, coeff_sum, map_sum]
  refine (Finset.sum_le_sum fun x _ => norm_sum_le _ _).trans ?_
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum (g := fun _ => b) ?_) (by simp)
  intro j _
  simp only [mul_assoc, coeff_C_mul, X, monomial_mul_monomial, coeff_monomial, one_mul]
  apply sparse_column _ hb
  · intro i
    split <;> simp [hv j, hb]
  · intro i k hi hk
    split at hi <;> split at hk <;> simp_all only [mul_zero, map_zero, ne_eq,
      not_true_eq_false] <;> apply Subtype.ext <;>
      apply ExponentBox.ext <;> grind

private lemma kron_col {A D : Type*} [Fintype A] [Fintype D] (τ : K →+* ℂ)
    (M : Matrix A A K) (N : Matrix D D K) (y : A × D) :
    ∑ x, ‖τ ((M ⊗ₖ N) x y)‖ =
      (∑ x, ‖τ (M x y.1)‖) * ∑ x, ‖τ (N x y.2)‖ := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ‖τ (M i y.1 * N j y.2)‖ = _
  rw [map_mul, norm_mul]

set_option maxHeartbeats 1200000 in
theorem jet_operator_norm (τ : K →+* ℂ) (full : Finset σ) (m L : ℕ)
    (v : α → σ → K) (w : α → R → List (Fin d)) {b : ℝ}
    (hb : 0 ≤ b) (hv : ∀ i j, ‖τ (v i j)‖ ≤ b) (hw : ∀ i r, (w i r).length ≤ 1)
    (y : (RetainedBox full m L × B) × (R → JetIndex d J)) :
    ∑ x, ‖τ ((∑ i, (retainedPhaseK full m L (v i) ⊗ₖ (1 : Matrix B B K)) ⊗ₖ
      tensorJetWord K J (w i)) x y)‖ ≤
      Fintype.card α * (Fintype.card σ : ℝ) * b * (1 + J : ℝ)^Fintype.card R := by
  simp only [Matrix.sum_apply, map_sum]
  refine (Finset.sum_le_sum fun x _ => norm_sum_le _ _).trans ?_
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum (g := fun _ =>
    (Fintype.card σ : ℝ) * b * (1 + J : ℝ)^Fintype.card R) ?_) (by simp [mul_assoc])
  intro i _
  rw [kron_col, kron_col]
  have hid : (∑ x, ‖τ ((1 : Matrix B B K) x y.1.2)‖) = 1 := by
    simp [Matrix.one_apply, apply_ite]
  rw [hid, mul_one]
  refine mul_le_mul (phase_col_bound τ full m L (v i) hb (hv i) _) ?_
    (by positivity) (by positivity)
  simp only [tensorJetWord, Matrix.of_apply, map_prod, norm_prod]
  rw [← Fintype.prod_sum (fun r x =>
    ‖τ (((w i r).map (jetPartial K J)).prod x (y.2 r))‖)]
  refine le_trans (Finset.prod_le_prod₀ (fun r _ => by positivity)
    (fun r _ => jet_one_bound τ (w i r) (hw i r) (y.2 r))) ?_
  simp

end Q484.Smooth
