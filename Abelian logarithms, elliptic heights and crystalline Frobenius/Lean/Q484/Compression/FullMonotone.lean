import Q484.Compression.MultiDegree

namespace Q484.Compression
open MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
  {A : Matrix σ σ ℂ} {d e : σ →₀ ℕ}

theorem fullExponent_mono {full : Set σ}
    (hA : ∀ x ∈ full, linearFormSub A x = X x)
    (h : (aeval (linearFormSub A) (monomial d (1 : ℂ))).coeff e ≠ 0) :
    ∀ x ∈ full, d x ≤ e x := by
  intro x hx
  by_contra! hlt
  have hle : Finsupp.single x (d x) ≤ d := by
    intro i
    by_cases hi : x = i
    · subst i
      simp
    · simp [Finsupp.single_apply, hi]
  have hfactor : monomial d (1 : ℂ) =
      monomial (d - Finsupp.single x (d x)) (1 : ℂ) * X x ^ d x := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, tsub_add_cancel_of_le hle, one_mul]
  have hn : ¬ Finsupp.single x (d x) ≤ e := by
    intro he
    exact hlt.not_ge (by simpa using he x)
  apply h
  rw [hfactor, map_mul, map_pow, aeval_X, hA x hx, X_pow_eq_monomial,
    coeff_mul_monomial', if_neg hn]

theorem properDegree_antitone {full : Finset σ}
    (hA : ∀ x ∈ full, linearFormSub A x = X x)
    (h : (aeval (linearFormSub A) (monomial d (1 : ℂ))).coeff e ≠ 0) :
    blockDegree fullᶜ e ≤ blockDegree fullᶜ d := by
  have hmono : blockDegree full d ≤ blockDegree full e :=
    Finset.sum_le_sum (fun x hx => fullExponent_mono (full := ↑full) hA h x hx)
  have heq : e.degree = d.degree := by
    by_contra hn
    exact h ((substitution_homogeneous A d).coeff_eq_zero hn)
  rw [← blockDegree_split full e, ← blockDegree_split full d] at heq
  omega

end Q484.Compression
