import Q484.Arch.Series

namespace Q484.Arch

open MvPolynomial

theorem mapped_eval_le {F σ : Type*} [Field F] (τ : F →+* ℂ)
    (q : MvPolynomial σ F) {D : ℕ} {W B : ℝ} (hd : q.totalDegree ≤ D)
    (hm : (∑ e ∈ q.support, ‖τ (q.coeff e)‖) ≤ B)
    (hW : 1 ≤ W) (z : σ → ℂ) (hz : ∀ i, ‖z i‖ ≤ W) :
    ‖eval z (MvPolynomial.map τ q)‖ ≤ B * W ^ D := by
  classical
  have he : eval z (MvPolynomial.map τ q) =
      ∑ e ∈ q.support, τ (q.coeff e) * ∏ i ∈ e.support, z i ^ e i := by
    conv_lhs => rw [MvPolynomial.as_sum q]
    simp only [map_sum, MvPolynomial.map_monomial, MvPolynomial.eval_monomial]
    rfl
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hm
    (pow_nonneg (zero_le_one.trans hW) D)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun e he' => ?_
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hdeg : (∑ i ∈ e.support, e i) ≤ D := (le_totalDegree he').trans hd
  refine le_trans ?_ (pow_le_pow_right₀ hW hdeg)
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _

/-- For fixed row and embedding, β can contain the frequency, sign,
block and all other labels. The coefficient in the auxiliary variables
is taken after extracting the multivariate jet. -/
theorem joint_jet_coeff {F σ V β : Type*} [Field F] [Fintype V] {d D J : ℕ}
    (τ : F →+* ℂ) (q : β → MvPolynomial σ F)
    {W B r : ℝ} (hW : 1 ≤ W) (hr : 0 < r) (hr' : r ≤ 1)
    (hd : ∀ l, (q l).totalDegree ≤ D)
    (hm : ∀ l, (∑ e ∈ (q l).support, ‖τ ((q l).coeff e)‖) ≤ B)
    (z : β → (V → ℂ) → (Fin d → ℂ) → σ → ℂ)
    (hz : ∀ l (v : V → ℂ) (w : Fin d → ℂ), (∀ i, ‖v i‖ = 1) →
      (∀ i, ‖w i‖ = 1) → ∀ i, ‖z l v w i‖ ≤ W)
    (a : β → (Fin d → ℕ) → MvPolynomial V F)
    (hs : ∀ l (v : V → ℂ) (w : Fin d → ℂ), (∀ i, ‖v i‖ = 1) →
      (∀ i, ‖w i‖ = 1) →
      HasSum (fun k => eval v (MvPolynomial.map τ (a l k)) *
        (r : ℂ) ^ (∑ i, k i) * ∏ i, w i ^ k i)
        (eval (z l v w) (MvPolynomial.map τ (q l)))) :
    ∀ l (k : Fin d → ℕ), (∑ i, k i) ≤ J → ∀ e,
      ‖τ ((a l k).coeff e)‖ ≤ B * W ^ D / r ^ J := by
  intro l k hk e
  rw [← MvPolynomial.coeff_map]
  apply polydisc_coeff_le
  intro v hv
  have hsum := fun (w : Fin d → ℂ) (hw : ∀ i, ‖w i‖ = 1) => hs l v w hv hw
  have hc : Summable (fun j => ‖eval v (MvPolynomial.map τ (a l j)) *
      (r : ℂ) ^ (∑ i, j i)‖) := by
    simpa using (hsum (fun _ => 1) (by simp)).summable.norm
  have he := polycircle_series_coeff_le
    (fun j => eval v (MvPolynomial.map τ (a l j)) * (r : ℂ) ^ (∑ i, j i))
    k (fun w => eval (z l v w) (MvPolynomial.map τ (q l))) hc hsum
    (fun w hw => mapped_eval_le τ _ (hd l) (hm l) hW _ (hz l v w hv hw))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le] at he
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr' hk)
    (norm_nonneg _)).trans he

end Q484.Arch
