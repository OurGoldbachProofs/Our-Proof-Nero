import Q484.AddBounds.RealPower

namespace Q484.AddChange
open NumberField Filter MvPolynomial

variable {D I K : Type} [Field K]

private theorem product_bound {L : Type} [NormedField L] (x : I → L) (R : ℝ)
    (hR : 1 ≤ R) (hx : ∀ j, ‖x j‖ ≤ R) (e : I →₀ ℕ)
    {d : ℕ} (he : (∑ j ∈ e.support, e j) ≤ d) :
    ‖∏ j ∈ e.support, x j ^ e j‖ ≤ R ^ d := by
  rw [norm_prod]
  calc
    _ ≤ ∏ j ∈ e.support, R ^ e j := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
      intro j _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hx j) _
    _ ≤ R ^ d := by rw [Finset.prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ hR he

/-- A common degree and adelic constants for polynomial changes of chart.
The exponent normalizing the absolute value only acts on the coefficient bound. -/
theorem eval_bounds [NumberField K] [Finite D] (P : D → MvPolynomial I K) :
    ∃ (d : ℕ) (C : ℝ) (B : FinitePlace K → ℝ),
      1 ≤ C ∧ (∀ v, 1 ≤ B v) ∧ (∀ᶠ v in cofinite, B v = 1) ∧
      (∀ [Algebra K ℂ] (a : D) (x : I → ℂ) (R : ℝ), 1 ≤ R →
        (∀ j, ‖x j‖ ≤ R) → ‖aeval x (P a)‖ ≤ C * R ^ d) ∧
      (∀ (v : FinitePlace K) (t : ℝ), 0 < t →
        ∀ (L : Type) [NormedField L] [IsUltrametricDist L] [Algebra K L],
          (∀ z : K, ‖algebraMap K L z‖ = (v z)^t) →
          ∀ (a : D) (x : I → L) (R : ℝ), 1 ≤ R →
            (∀ j, ‖x j‖ ≤ R) → ‖aeval x (P a)‖ ≤ (B v)^t * R ^ d) := by
  classical
  letI := Fintype.ofFinite D
  letI := Fintype.ofFinite (K →ₐ[ℚ] ℂ)
  let d := Finset.univ.sup (fun a => (P a).totalDegree)
  have hd (a : D) (e : I →₀ ℕ) (he : e ∈ (P a).support) :
      (∑ j ∈ e.support, e j) ≤ d :=
    (le_totalDegree he).trans (Finset.le_sup (f := fun b => (P b).totalDegree)
      (Finset.mem_univ a))
  let cost := fun u : (K →ₐ[ℚ] ℂ) × D =>
    ∑ e ∈ (P u.2).support, ‖u.1 ((P u.2).coeff e)‖
  have hcost : ∀ u, 0 ≤ cost u := fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨d, 1 + ∑ u, cost u, AddBounds.finiteEvalBound P,
    le_add_of_nonneg_right (Finset.sum_nonneg fun u _ => hcost u),
    fun v => (AddBounds.finiteEvalBound_spec P v).1, AddBounds.almost_finiteEvalBound P, ?_, ?_⟩
  · intro alg a x R hR hx
    let u := ((algebraMap K ℂ).toRatAlgHom, a)
    have hc := Finset.single_le_sum (f := cost) (fun i _ => hcost i) (Finset.mem_univ u)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (hc.trans (le_add_of_nonneg_left zero_le_one)) (pow_nonneg (zero_le_one.trans hR) d))
    change ‖aeval x (P a)‖ ≤
      (∑ e ∈ (P a).support, ‖algebraMap K ℂ ((P a).coeff e)‖) * R ^ d
    conv_lhs => rw [MvPolynomial.as_sum (P a), map_sum]
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro e he
    rw [aeval_monomial, norm_mul]
    exact mul_le_mul_of_nonneg_left (product_bound x R hR hx e (hd a e he)) (norm_nonneg _)
  · intro v t ht L inst ult alg hv a x R hR hx
    obtain ⟨hB, hb⟩ := AddBounds.finiteEvalBound_spec P v
    have hBt := Real.rpow_nonneg (zero_le_one.trans hB) t
    conv_lhs => rw [MvPolynomial.as_sum (P a), map_sum, ← Finset.sum_attach]
    apply Q484.Local.receiving_sum IsUltrametricDist.norm_add_le_max _
      (mul_nonneg hBt (pow_nonneg (zero_le_one.trans hR) d))
    intro e
    rw [aeval_monomial, norm_mul, hv]
    exact mul_le_mul (Real.rpow_le_rpow (apply_nonneg v _) (hb a e.val e.property) ht.le)
      (product_bound x R hR hx e.val (hd a e.val e.property)) (norm_nonneg _) hBt

end Q484.AddChange
