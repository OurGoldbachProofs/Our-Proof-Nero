import Q484.Criterion.CorrectedFrob

namespace Q484.TraceComplex
open Q484.Criterion

variable {R C I : Type*} [Fintype R] [Fintype C]

/-- One selected complex embedding, including its trace coefficient. -/
theorem modelError (t : ℕ) (x y : R → C → ℂ) (w : ℂ) {P H : ℝ}
    (hp : 0 ≤ P) (hw : ‖w‖ ≤ (2 : ℝ) ^ (P / 3))
    (hx : ∀ i j, ‖x i j‖ ≤ (2 : ℝ) ^ H)
    (he : ∀ i j, ‖x i j - y i j‖ ≤ (2 : ℝ) ^ (-P))
    (X Y : EuclideanSpace ℂ ((Fin t → R) × (Fin t → C)))
    (hX : ∀ j, X j = ∏ k, x (j.1 k) (j.2 k))
    (hY : ∀ j, Y j = ∏ k, y (j.1 k) (j.2 k)) :
    ‖w • X - w • Y‖ ≤ Real.sqrt (Fintype.card ((Fin t → R) × (Fin t → C))) *
      ((2 : ℝ) ^ (-P / 2) * t * (1 + (2 : ℝ) ^ H) ^ t) := by
  have hδ : (2 : ℝ) ^ (-P) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hp)
  have hy (i j) : ‖y i j‖ ≤ 1 + (2 : ℝ) ^ H := by
    have h := norm_sub_le (x i j) (x i j - y i j)
    rw [sub_sub_cancel] at h
    exact h.trans ((add_le_add (hx i j) ((he i j).trans hδ)).trans_eq (add_comm _ _))
  have hcoef : ‖w‖ * (2 : ℝ) ^ (-P) ≤ (2 : ℝ) ^ (-P / 2) := by
    refine (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (2 : ℝ) ^ (-P))).trans ?_
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  apply corrected_frob_bound _ _ (by positivity)
  intro j
  change ‖w * X j - w * Y j‖ ≤ _
  rw [← mul_sub, norm_mul, hX, hY]
  have hprod := corrected_product_error (show 1 ≤ 1 + (2 : ℝ) ^ H from
    le_add_of_nonneg_right (by positivity))
    (show 0 ≤ (2 : ℝ) ^ (-P) by positivity) t
    (fun k => x (j.1 k) (j.2 k)) (fun k => y (j.1 k) (j.2 k))
    (fun k => (hx _ _).trans (le_add_of_nonneg_left zero_le_one))
    (fun k => hy _ _) (fun k => he _ _)
  refine (mul_le_mul_of_nonneg_left hprod (norm_nonneg w)).trans ?_
  rw [← mul_assoc, mul_left_comm ‖w‖ (t : ℝ), mul_comm (t : ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity))
    (by positivity)

theorem modelErrorSum [Fintype I] (t : ℕ) (x y : I → R → C → ℂ) (w : I → ℂ)
    {P H : ℝ} (hp : 0 ≤ P) (hw : ∀ σ, ‖w σ‖ ≤ (2 : ℝ) ^ (P / 3))
    (hx : ∀ σ i j, ‖x σ i j‖ ≤ (2 : ℝ) ^ H)
    (he : ∀ σ i j, ‖x σ i j - y σ i j‖ ≤ (2 : ℝ) ^ (-P))
    (X Y : I → EuclideanSpace ℂ ((Fin t → R) × (Fin t → C)))
    (hX : ∀ σ j, X σ j = ∏ k, x σ (j.1 k) (j.2 k))
    (hY : ∀ σ j, Y σ j = ∏ k, y σ (j.1 k) (j.2 k)) :
    ‖(∑ σ, w σ • X σ) - ∑ σ, w σ • Y σ‖ ≤
      Fintype.card I * (Real.sqrt (Fintype.card ((Fin t → R) × (Fin t → C))) *
        ((2 : ℝ) ^ (-P / 2) * t * (1 + (2 : ℝ) ^ H) ^ t)) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun σ _ =>
    modelError t (x σ) (y σ) (w σ) hp (hw σ) (hx σ) (he σ) (X σ) (Y σ) (hX σ) (hY σ))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using bound

theorem modelErrorFilter [Fintype I] (t : ℕ) (S : Finset I) (x y : I → R → C → ℂ)
    (w : I → ℂ) {P H : ℝ} (hp : 0 ≤ P) (hw : ∀ σ ∈ S, ‖w σ‖ ≤ (2 : ℝ) ^ (P / 3))
    (hx : ∀ σ ∈ S, ∀ i j, ‖x σ i j‖ ≤ (2 : ℝ) ^ H)
    (he : ∀ σ ∈ S, ∀ i j, ‖x σ i j - y σ i j‖ ≤ (2 : ℝ) ^ (-P))
    (X Y : I → EuclideanSpace ℂ ((Fin t → R) × (Fin t → C)))
    (hX : ∀ σ ∈ S, ∀ j, X σ j = ∏ k, x σ (j.1 k) (j.2 k))
    (hY : ∀ σ ∈ S, ∀ j, Y σ j = ∏ k, y σ (j.1 k) (j.2 k)) :
    ‖(∑ σ ∈ S, w σ • X σ) - ∑ σ ∈ S, w σ • Y σ‖ ≤
      Fintype.card I * (Real.sqrt (Fintype.card ((Fin t → R) × (Fin t → C))) *
        ((2 : ℝ) ^ (-P / 2) * t * (1 + (2 : ℝ) ^ H) ^ t)) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have bound := Finset.sum_le_sum (s := S) (fun σ hs =>
    modelError t (x σ) (y σ) (w σ) hp (hw σ hs) (hx σ hs) (he σ hs)
      (X σ) (Y σ) (hX σ hs) (hY σ hs))
  rw [Finset.sum_const, nsmul_eq_mul] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Finset.card_le_univ S) (by positivity))

end Q484.TraceComplex
