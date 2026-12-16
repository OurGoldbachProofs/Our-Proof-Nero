import Mathlib

noncomputable section
namespace Q484.Compression
open MvPolynomial

variable {σ : Type*}

def polyMul (p : MvPolynomial σ ℂ) : Module.End ℂ (MvPolynomial σ ℂ) :=
  LinearMap.mul ℂ _ p

@[simp] theorem polyMul_apply (p q : MvPolynomial σ ℂ) : polyMul p q = p * q := rfl

theorem polyMul_coeff_of_not_le (p : MvPolynomial σ ℂ) (d e : σ →₀ ℕ)
    (h : ¬ d ≤ e) : (polyMul p (monomial d 1)).coeff e = 0 := by
  classical
  rw [polyMul_apply, mul_comm, coeff_monomial_mul', ite_eq_right h]

theorem polyMul_coeff_of_lt_coord (p : MvPolynomial σ ℂ) (d e : σ →₀ ℕ)
    (h : ∃ x, e x < d x) : (polyMul p (monomial d 1)).coeff e = 0 := by
  obtain ⟨x, hx⟩ := h
  exact polyMul_coeff_of_not_le p d e (fun he => (hx.not_ge (he x)))

theorem polyMul_coeff_of_lt_degree (p : MvPolynomial σ ℂ) (d e : σ →₀ ℕ)
    (h : e.degree < d.degree) : (polyMul p (monomial d 1)).coeff e = 0 := by
  classical
  apply polyMul_coeff_of_not_le
  intro he
  apply h.not_ge
  change (∑ x ∈ d.support, d x) ≤ ∑ x ∈ e.support, e x
  refine (Finset.sum_le_sum (s := d.support) (fun x _ => he x)).trans ?_
  apply Finset.sum_le_sum_of_subset
  intro x hx
  exact Finsupp.mem_support_iff.mpr
    (Nat.ne_of_gt ((Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)).trans_le (he x)))

end Q484.Compression
