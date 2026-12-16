import Q484.ReceivingFull.Taylor
import Q484.Local.DiscPrecision

namespace Q484.ReceivingFull
open Q484.Local MvPolynomial
noncomputable section

/-- The two contributions to the coefficient bound may be paid separately. -/
theorem taylorGaussCost {M δ P : ℝ} {J : ℕ} (hd : 0 < δ)
    (chart : M ≤ (2 : ℝ) ^ P) (jet : (1 / δ) ^ J ≤ (2 : ℝ) ^ P) :
    M / δ ^ J ≤ (2 : ℝ) ^ (2 * P) := by
  rw [two_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  rw [one_div, inv_pow] at jet
  rw [div_eq_mul_inv]
  exact mul_le_mul chart jet (by positivity) (by positivity)

variable {n l : ℕ} {K : Type} [NormedField K] [CompleteSpace K]

/-- The actual multivariate disc jet, with the marked translation evaluated
after the joint truncation. The loss for extracting the remaining coefficient
is bounded by the inverse J-th power of the chart radius. -/
theorem taylorDiscTail (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (x : K) (v : Fin n → K) (coeff : (Fin l → ℕ) → K) (j : Fin l → ℕ)
    (ultra : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    {J : ℕ} (hj : (∑ i, j i) ≤ J) {M δ P θ : ℝ}
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hx : ‖x‖ ≤ 1)
    (hv : ∀ i, ‖v i‖ ≤ θ * δ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hp : 0 ≤ P) (cost : M / δ ^ J ≤ (2 : ℝ) ^ (2 * P))
    (gauss : ∀ k, ‖coeff k‖ * δ ^ (∑ i, k i) ≤ M)
    {value : K} (series : HasSum (fun k => coeff k *
      (∏ i, (X i + C (discOffset h x v i)) ^ k i).coeff
        (Finsupp.equivFunOnFinite.symm j)) value) :
    ‖value - eval (discParameter v) (discJet h x (taylorOrder P θ) J coeff j)‖ ≤
      (2 : ℝ) ^ (-40 * (2 * P)) := by
  have hm := (mul_nonneg (norm_nonneg _) (pow_nonneg hd.le _)).trans (gauss 0)
  have hr := mul_pos hθ hd
  have margin : θ * δ < δ := by simpa using mul_lt_mul_of_pos_right hθ1 hd
  have hs := discDouble h x v coeff j ultra hd hd1 hr margin hx hv gauss
  have he := discFubini h x v coeff j hs series
  have hg := discGauss h x v coeff j ultra hx
    (fun i => (hv i).trans (margin.le.trans hd1)) hm hd hd1 gauss
  have hb := discJet_tail h x v coeff j ultra (taylorOrder P θ) J hj
    (div_nonneg hm (pow_nonneg hd.le _)) hr.le margin hv hg he
  have hc : M / δ ^ (∑ i, j i) ≤ (2 : ℝ) ^ (2 * P) :=
    (div_le_div_of_nonneg_left hm (pow_pos hd _) (pow_le_pow_of_le_one hd.le hd1 hj)).trans cost
  obtain ⟨hlog, hdecay⟩ := taylorDecay hθ hθ1
  have ratio : θ * δ / δ ≤ (2 : ℝ) ^ (-Real.logb 2 (1 / θ)) := by
    rw [mul_div_cancel_right₀ _ hd.ne', hdecay]
  rw [norm_sub_rev]
  refine hb.trans (taylorPrecision hr.le hd hc ratio ?_)
  rw [taylorOrder_eq]
  exact taylorOrderBudget (by positivity) hlog le_rfl (taylorScale hlog)

end
end Q484.ReceivingFull
