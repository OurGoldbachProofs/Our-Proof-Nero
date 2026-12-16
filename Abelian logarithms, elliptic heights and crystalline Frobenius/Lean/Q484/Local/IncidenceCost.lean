import Q484.Local.ChartPolynomial
import Q484.Local.PlaceProduct

namespace Q484.Local

open NumberField Module

/-- Product formula with the exact weights used by Mathlib, for the
nonzero value of the incidence equation. -/
theorem incidence_product_log {K : Type*} [Field K] [NumberField K]
    (x : K) (hx : x ≠ 0) (s : Finset (FinitePlace K))
    (hs : ∀ v : FinitePlace K, v ∉ s → v x = 1) :
    (∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v x)) +
      (∑ v ∈ s, Real.log (v x)) = 0 := by
  classical
  have h := NumberField.prod_abs_eq_one hx
  have hf : (∏ᶠ v : FinitePlace K, v x) = ∏ v ∈ s, v x := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    exact Classical.byContradiction fun hn => hv (hs v hn)
  rw [hf] at h
  have ha (v : InfinitePlace K) (_ : v ∈ Finset.univ) :
      v x ^ v.mult ≠ 0 := pow_ne_zero _ ((map_ne_zero v).mpr hx)
  have hb (v : FinitePlace K) (_ : v ∈ s) : v x ≠ 0 := (map_ne_zero v).mpr hx
  have hl := congrArg Real.log h
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr ha) (Finset.prod_ne_zero_iff.mpr hb),
    Real.log_prod ha, Real.log_prod hb, Real.log_one] at hl
  simpa only [Real.log_pow] using hl

/-- The inverse of the normalized equation has logarithmic cost at most
the coefficient cost plus degree times the torsion height. The local
normalizer has logarithm r v in natural units. -/
theorem incidence_inverse_cost {W : Type*} (s : Finset W)
    (w y r c b : W → ℝ) (d m : ℕ) (C H : ℝ)
    (hw : ∀ v ∈ s, 0 ≤ w v) (hy : ∀ v ∈ s, 0 < y v)
    (hp : ∑ v ∈ s, w v * Real.log (y v) = 0)
    (hc : ∑ v ∈ s, w v * c v ≤ C) (hb : ∑ v ∈ s, w v * b v ≤ H)
    (hr : ∀ v ∈ s, r v ≤ c v + b v * d)
    (he : ∀ v ∈ s, Real.log (y v) ≤ c v + b v * d) :
    ∑ v ∈ s, w v * Real.log (max 1 ((Real.exp (r v) / y v) ^ m)) ≤
      (C + H * d) * m := by
  calc
    _ ≤ ∑ v ∈ s, w v * ((c v + b v * d - Real.log (y v)) * m) := by
      refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hw v hv)
      rcases le_total ((Real.exp (r v) / y v) ^ m) 1 with h | h
      · rw [max_eq_left h, Real.log_one]
        exact mul_nonneg (sub_nonneg.mpr (he v hv)) (Nat.cast_nonneg _)
      · rw [max_eq_right h, Real.log_pow, Real.log_div (Real.exp_pos _).ne' (hy v hv).ne',
          Real.log_exp, mul_comm]
        exact mul_le_mul_of_nonneg_right (sub_le_sub (hr v hv) le_rfl) (Nat.cast_nonneg _)
    _ ≤ _ := by
      simp only [← mul_assoc, ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, hp, sub_zero]
      exact mul_le_mul_of_nonneg_right (chart_polynomial_height s w c b d C H hc hb)
        (Nat.cast_nonneg _)

end Q484.Local

namespace Q484.Local
open NumberField Module

theorem incidence_number_field_cost {K : Type*} [Field K] [NumberField K]
    (x : K) (hx : x ≠ 0) (s : Finset (FinitePlace K))
    (hs : ∀ v : FinitePlace K, v ∉ s → v x = 1)
    (r c b : InfinitePlace K ⊕ FinitePlace K → ℝ) (d m : ℕ) (C H : ℝ) :
    let places := (Finset.univ : Finset (InfinitePlace K)).disjSum s
    let w : InfinitePlace K ⊕ FinitePlace K → ℝ :=
      Sum.elim (fun v => (v.mult : ℝ) / finrank ℚ K) (fun _ => 1 / (finrank ℚ K : ℝ))
    let y : InfinitePlace K ⊕ FinitePlace K → ℝ :=
      Sum.elim (fun v => v x) (fun v => v x)
    (∑ v ∈ places, w v * c v ≤ C) → (∑ v ∈ places, w v * b v ≤ H) →
    (∀ v ∈ places, r v ≤ c v + b v * d) →
    (∀ v ∈ places, Real.log (y v) ≤ c v + b v * d) →
    ∑ v ∈ places, w v * Real.log (max 1 ((Real.exp (r v) / y v) ^ m)) ≤
      (C + H * d) * m := by
  intro places w y hc hb hr he
  refine incidence_inverse_cost places w y r c b d m C H ?_ ?_ ?_ hc hb hr he
  · intro v _
    cases v <;> simp only [w, Sum.elim_inl, Sum.elim_inr] <;> positivity
  · intro v _
    cases v with
    | inl u => exact lt_of_le_of_ne (NonnegHomClass.apply_nonneg u x) (Ne.symm ((map_ne_zero u).mpr hx))
    | inr u => exact lt_of_le_of_ne (NonnegHomClass.apply_nonneg u x) (Ne.symm ((map_ne_zero u).mpr hx))
  · simp only [places, Finset.sum_disjSum, w, y, Sum.elim_inl, Sum.elim_inr,
      div_mul_eq_mul_div, one_mul, ← Finset.sum_div, ← add_div,
      incidence_product_log x hx s hs, zero_div]

end Q484.Local

namespace Q484.Local

/-- Feed the affine case r = 0 of incidence_inverse_cost into the
coefficient hypothesis of incidence_distance, simultaneously for all i. -/
theorem incidence_quotient_bound {F I : Type*} [NormedField F]
    (a : I → F) (x : F) (m : ℕ) (B : ℝ)
    (ha : ∀ i, ‖a i‖ ≤ Real.exp B) :
    ∀ i, ‖a i / x ^ m‖ ≤
      Real.exp (B + Real.log (max 1 ((Real.exp 0 / ‖x‖) ^ m))) := by
  intro i
  rw [norm_div, norm_pow, Real.exp_add, Real.exp_log
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), Real.exp_zero, one_div, inv_pow,
    div_eq_mul_inv]
  exact mul_le_mul (ha i) (le_max_right _ _) (by positivity) (Real.exp_pos _).le

end Q484.Local
