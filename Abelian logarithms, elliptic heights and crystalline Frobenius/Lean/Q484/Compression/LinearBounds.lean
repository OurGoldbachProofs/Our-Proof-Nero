import Q484.Compression.Substitution

namespace Q484.Compression
open MvPolynomial
variable {σ : Type*} [Fintype σ]

private theorem linearFormSub_step {A : Matrix σ σ ℂ} {R B : ℝ}
    (hR : 0 ≤ R) (hA : ∀ i j, ‖A i j‖ ≤ R) (i : σ)
    {P : MvPolynomial σ ℂ} (hp : ∀ d, ‖P.coeff d‖ ≤ B) (d : σ →₀ ℕ) :
    ‖(linearFormSub A i * P).coeff d‖ ≤ (Fintype.card σ * R) * B := by
  classical
  have hb := (norm_nonneg _).trans (hp 0)
  rw [linearFormSub, Finset.sum_mul, coeff_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : σ, R * B := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_assoc, coeff_C_mul, norm_mul, coeff_X_mul']
      apply mul_le_mul (hA i j) _ (norm_nonneg _) hR
      split
      · exact hp _
      · simpa using hb
    _ = _ := by simp [mul_assoc]

theorem substitution_coeff_norm_le {A : Matrix σ σ ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hA : ∀ i j, ‖A i j‖ ≤ R) (m d : σ →₀ ℕ) :
    ‖(aeval (linearFormSub A) (monomial m (1 : ℂ))).coeff d‖ ≤
      (Fintype.card σ * R) ^ m.degree := by
  classical
  induction m using Finsupp.induction generalizing d with
  | zero =>
    rw [monomial_zero', C_1, map_one, coeff_one, map_zero, pow_zero]
    split <;> simp
  | single_add i n m _ hne ih =>
    clear hne
    induction n generalizing d with
    | zero => simpa using ih d
    | succ n hn =>
      have e : Finsupp.single i (n + 1) + m =
          Finsupp.single i 1 + (Finsupp.single i n + m) := by
        rw [add_comm n, Finsupp.single_add, add_assoc]
      have f (k : σ →₀ ℕ) : monomial (Finsupp.single i 1 + k) (1 : ℂ) =
          X i * monomial k 1 := by
        rw [X, monomial_mul_monomial, one_mul]
      rw [e, f, map_mul, aeval_X, map_add, Finsupp.degree_single, pow_add, pow_one]
      exact linearFormSub_step hR hA i hn d

end Q484.Compression
