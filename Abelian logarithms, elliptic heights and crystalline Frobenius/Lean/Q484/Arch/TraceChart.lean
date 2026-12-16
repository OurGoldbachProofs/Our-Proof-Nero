import Q484.Arch.FixedTrace

namespace Q484.Arch
open MvPolynomial
variable {σ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinates are t, the basis functions and the single reciprocal
discriminant. These generators are fixed independently of the section. -/
noncomputable def traceChart (A : Matrix ι ι (MvPolynomial σ ℂ))
    (v : ι → MvPolynomial σ ℂ) : MvPolynomial (σ ⊕ ι ⊕ Unit) ℂ :=
  ∑ i, rename Sum.inl (traceNumerator A v i) * X (Sum.inr (Sum.inl i)) *
    X (Sum.inr (Sum.inr ()))

theorem traceChart_eval (A : Matrix ι ι (MvPolynomial σ ℂ))
    (v : ι → MvPolynomial σ ℂ) (z : (σ ⊕ ι ⊕ Unit) → ℂ) :
    eval z (traceChart A v) = ∑ i, eval (fun j => z (Sum.inl j)) (traceNumerator A v i) *
      z (Sum.inr (Sum.inl i)) * z (Sum.inr (Sum.inr ())) := by
  simp only [traceChart, map_sum, map_mul, eval_X, eval_rename, Function.comp_def]

theorem traceChart_degree (A : Matrix ι ι (MvPolynomial σ ℂ))
    (v : ι → MvPolynomial σ ℂ) {D : ℕ} (hd : ∀ j, (v j).totalDegree ≤ D) :
    (traceChart A v).totalDegree ≤
      (Finset.univ.sup fun i => Finset.univ.sup fun j => (A.adjugate i j).totalDegree) +
        D + 1 + 1 := by
  classical
  unfold traceChart
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro i hi
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (totalDegree_X _).le)
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (totalDegree_X _).le)
  refine (totalDegree_rename_le _ _).trans ((traceNumerator_totalDegree A v i hd).trans ?_)
  exact Nat.add_le_add_right (Finset.le_sup
    (f := fun i => Finset.univ.sup fun j => (A.adjugate i j).totalDegree) hi) _

theorem traceChart_bound (A : Matrix ι ι (MvPolynomial σ ℂ))
    (v : ι → MvPolynomial σ ℂ) {B : ℝ}
    (hv : ∀ j (t : σ → ℂ), (∀ k, ‖t k‖ = 1) → ‖eval t (v j)‖ ≤ B)
    (z : (σ ⊕ ι ⊕ Unit) → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ‖eval z (traceChart A v)‖ ≤
      (∑ i, ∑ j, ∑ e ∈ (A.adjugate i j).support, ‖(A.adjugate i j).coeff e‖) * B := by
  rw [traceChart_eval, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_mul, hz, hz, mul_one, mul_one]
  rw [traceNumerator, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left (hv j _ (fun k => hz (Sum.inl k))) (norm_nonneg _) |>.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans
    (hv j (fun k => z (Sum.inl k)) (fun k => hz (Sum.inl k))))
  rw [MvPolynomial.eval_eq]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_prod, hz]

end Q484.Arch
