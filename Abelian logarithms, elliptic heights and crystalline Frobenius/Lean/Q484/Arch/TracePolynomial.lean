import Mathlib

/-! Lines 861–868. The polynomial trace vector is the varying input.
The adjugate is fixed before choosing the approximation order. -/
noncomputable section
namespace Q484.Arch
open MvPolynomial

variable {σ ι : Type*}

theorem fixedPolynomial_coeff_mul (p q : MvPolynomial σ ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hq : ∀ e, ‖q.coeff e‖ ≤ B) (d : σ →₀ ℕ) :
    ‖(p * q).coeff d‖ ≤ (∑ e ∈ p.support, ‖p.coeff e‖) * B := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p, Finset.sum_mul, MvPolynomial.coeff_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro e _
  rw [MvPolynomial.coeff_monomial_mul']
  split
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hq _) (norm_nonneg _)
  · rw [norm_zero]
    exact mul_nonneg (norm_nonneg _) hB

variable [Fintype ι] [DecidableEq ι]

def traceNumerator (A : Matrix ι ι (MvPolynomial σ ℂ))
    (b : ι → MvPolynomial σ ℂ) (i : ι) : MvPolynomial σ ℂ :=
  ∑ j, A.adjugate i j * b j

theorem traceNumerator_totalDegree (A : Matrix ι ι (MvPolynomial σ ℂ))
    (b : ι → MvPolynomial σ ℂ) (i : ι) {D : ℕ} (hb : ∀ j, (b j).totalDegree ≤ D) :
    (traceNumerator A b i).totalDegree ≤
      (Finset.univ.sup fun j => (A.adjugate i j).totalDegree) + D := by
  unfold traceNumerator
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro j hj
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add (Finset.le_sup (f := fun k => (A.adjugate i k).totalDegree) hj) (hb j))

theorem traceNumerator_coeff (A : Matrix ι ι (MvPolynomial σ ℂ))
    (b : ι → MvPolynomial σ ℂ) (i : ι) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ j e, ‖(b j).coeff e‖ ≤ B) (d : σ →₀ ℕ) :
    ‖(traceNumerator A b i).coeff d‖ ≤
      (∑ j, ∑ e ∈ (A.adjugate i j).support, ‖(A.adjugate i j).coeff e‖) * B := by
  unfold traceNumerator
  rw [MvPolynomial.coeff_sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
    fixedPolynomial_coeff_mul _ _ hB (hb j) d)

end Q484.Arch
