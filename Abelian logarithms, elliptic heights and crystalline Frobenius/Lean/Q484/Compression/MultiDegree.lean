import Q484.Compression.Trunc
import Q484.Compression.Substitution

namespace Q484.Compression

open MvPolynomial

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

def blockDegree (s : Finset σ) (e : σ →₀ ℕ) : ℕ := ∑ x ∈ s, e x

theorem blockDegree_split (full : Finset σ) (e : σ →₀ ℕ) :
    blockDegree fullᶜ e + blockDegree full e = e.degree := by
  unfold blockDegree
  rw [add_comm, Finset.sum_add_sum_compl]
  change (∑ x, e x) = ∑ x ∈ e.support, e x
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  simpa using hx

noncomputable def linearSubstitutionMatrix (A : Matrix σ σ ℂ) (e : ι → σ →₀ ℕ) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j => (aeval (linearFormSub A) (monomial (e j) (1 : ℂ))).coeff (e i)

theorem linearSubstitution_transfer (A : Matrix σ σ ℂ) (e : ι → σ →₀ ℕ)
    (full : Finset σ) (i j : ι) (h : linearSubstitutionMatrix A e i j ≠ 0) :
    blockDegree fullᶜ (e j) + blockDegree full (e j) ≤
      blockDegree fullᶜ (e i) + blockDegree full (e i) := by
  rw [blockDegree_split, blockDegree_split]
  by_contra hn
  exact h ((substitution_homogeneous A (e j)).coeff_eq_zero (ne_of_lt (lt_of_not_ge hn)))

-- Lines 669–674. Columns index input monomials. The index family can
-- omit arbitrary monomials killed by truncating the full variables.
theorem linearSubstitution_trunc_rank (A : Matrix σ σ ℂ) (e : ι → σ →₀ ℕ)
    (full : Finset σ) (J m : ℕ) (M R : Matrix ι ι ℂ)
    (box : ∀ i, ∀ x ∈ full, e i x < m) :
    let P : Matrix ι ι ℂ := properProjection (fun i => blockDegree fullᶜ (e i)) J
    let B := linearSubstitutionMatrix A e
    ((P * B * M * P - P * B * P * M * P) * R).rank ≤
      Fintype.card {i // blockDegree fullᶜ (e i) < J ∧
        J ≤ blockDegree fullᶜ (e i) + full.card * (m-1)} := by
  refine trunc_error_rank (fun i => blockDegree fullᶜ (e i))
    (fun i => blockDegree full (e i)) J (full.card * (m-1))
    (linearSubstitutionMatrix A e) M R ?_ (linearSubstitution_transfer A e full)
  intro i
  calc
    blockDegree full (e i) ≤ ∑ _x ∈ full, (m-1) := by
      apply Finset.sum_le_sum
      intro x hx
      have := box i x hx
      omega
    _ = _ := by simp

end Q484.Compression
