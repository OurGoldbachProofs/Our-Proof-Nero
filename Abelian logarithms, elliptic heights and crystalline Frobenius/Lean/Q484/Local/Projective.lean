import Q484.Local.Separation

namespace Q484.Local

variable {K ι κ σ τ : Type*} [NormedField K]

/-- Explicit coefficient bound for a fixed polynomial on a polydisk. -/
noncomputable def chartBound (P : MvPolynomial τ K) (B : τ → ℝ) : ℝ :=
  ∑ d ∈ P.support, ‖P.coeff d‖ * ∏ j ∈ d.support, B j ^ d j

theorem chart_eval_bound (P : MvPolynomial τ K) (z : τ → K) (B : τ → ℝ)
    (hz : ∀ j, ‖z j‖ ≤ B j) :
    ‖MvPolynomial.eval z P‖ ≤ chartBound P B := by
  rw [MvPolynomial.eval_eq]
  unfold chartBound
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro d _
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro j _
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hz j) _

/-- Lines 897–905. The variables are the inverse hyperplane coordinate,
the normalized projective coordinates, and the local vector coordinates.
A chart generator is supplied by its polynomial representative. -/
theorem shifted_chart_bound {υ : Type*}
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (X : ι → K) (Z : σ → ι → K) (i : ι)
    (s : Finset κ) (coeff : σ → ι → κ → K) (disp : σ → κ → K)
    {C δ c : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ δ) (small : C * δ < c)
    (sep : c ≤ ‖X i‖) (hx : ∀ j, ‖X j‖ ≤ 1)
    (hz : ∀ t, ∃ j, ‖Z t j‖ = 1) (hzle : ∀ t j, ‖Z t j‖ ≤ 1)
    (hc : ∀ t j k, ‖coeff t j k‖ ≤ C)
    (hy : ∀ t k, ‖disp t k‖ ≤ δ)
    (cross : ∀ t j, X i * Z t j - X j * Z t i =
      ∑ k ∈ s, coeff t j k * disp t k)
    (u : σ → υ → K) (B : υ → ℝ) (hu : ∀ t j, ‖u t j‖ ≤ B j)
    (P : MvPolynomial (Option (ι ⊕ υ)) K) (t : σ) :
    Z t i ≠ 0 ∧
      ‖MvPolynomial.eval (fun a => Option.elim a (Z t i)⁻¹ (Sum.elim (Z t) (u t))) P‖ ≤
        chartBound P (fun a => Option.elim a c⁻¹ (Sum.elim (fun _ => 1) B)) := by
  obtain ⟨lower, hn⟩ := normalized_shift_separation ultra X Z i s coeff disp
    hC hd small sep hx hz hc hy cross t
  refine ⟨hn, chart_eval_bound _ _ _ ?_⟩
  rintro (_ | (j | j))
  · change ‖(Z t i)⁻¹‖ ≤ c⁻¹
    rw [norm_inv, ← one_div, ← one_div c]
    exact one_div_le_one_div_of_le (lt_of_le_of_lt (mul_nonneg hC hd) small) lower
  · exact hzle t j
  · exact hu t j

end Q484.Local
