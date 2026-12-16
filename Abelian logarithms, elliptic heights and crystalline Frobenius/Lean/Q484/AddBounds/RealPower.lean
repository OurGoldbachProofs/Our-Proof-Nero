import Q484.AddBounds.Finite

namespace Q484.AddBounds
open NumberField Filter
universe u

variable {K α ι : Type*} [Field K] [NumberField K] [Finite α]
    (p : α → MvPolynomial ι K)

theorem finite_eval_le_rpow (v : FinitePlace K) (t : ℝ) (ht : 0 < t)
    (L : Type u) [NormedField L] [IsUltrametricDist L] [Algebra K L]
    (extending : ∀ z : K, ‖algebraMap K L z‖ = (v z) ^ t)
    (a : α) (x : ι → L) (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖MvPolynomial.aeval x (p a)‖ ≤ (finiteEvalBound p v) ^ t := by
  obtain ⟨h₁, h₂⟩ := finiteEvalBound_spec p v
  apply bounded_eval (p a) x _ (Real.rpow_nonneg (zero_le_one.trans h₁) t) _ hx
  intro d hd
  rw [extending]
  exact Real.rpow_le_rpow (apply_nonneg v _) (h₂ a d hd) ht.le

theorem almost_finiteEvalBound_rpow (β : FinitePlace K → ℝ) :
    ∀ᶠ v : FinitePlace K in cofinite, (finiteEvalBound p v) ^ (β v) = 1 := by
  filter_upwards [almost_finiteEvalBound p] with v hv
  rw [hv, Real.one_rpow]

theorem almost_finite_eval_rpow (β : FinitePlace K → ℝ) (hβ : ∀ v, 0 < β v) :
    ∀ᶠ v : FinitePlace K in cofinite,
      ∀ (L : Type u) [NormedField L] [IsUltrametricDist L] [Algebra K L],
        (∀ z : K, ‖algebraMap K L z‖ = (v z) ^ (β v)) →
        ∀ a (x : ι → L), (∀ i, ‖x i‖ ≤ 1) → ‖MvPolynomial.aeval x (p a)‖ ≤ 1 := by
  filter_upwards [almost_finiteEvalBound_rpow p β] with v hv
  intro L _ _ _ extending a x hx
  exact (finite_eval_le_rpow p v (β v) (hβ v) L extending a x hx).trans_eq hv

end Q484.AddBounds
