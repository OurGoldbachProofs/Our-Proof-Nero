import Q484.Local.GroupRankNormalized

namespace Q484.Local
open NumberField IsDedekindDomain
open scoped NumberField

/-- The ef-th root restricts to the ideal-norm absolute value of the
underlying finite place of ℚ (whose local degree is one). -/
theorem groupRankAbs_rat {F : Type} [Field F] [NumberField F] (v : FinitePlace F) :
    ∃ w : FinitePlace ℚ, ∀ z : ℚ, groupRankAbs v (algebraMap ℚ F z) = w z := by
  let q := v.maximalIdeal
  let p : HeightOneSpectrum (𝓞 ℚ) :=
    ⟨q.asIdeal.under (𝓞 ℚ), inferInstance, Ideal.under_ne_bot (𝓞 ℚ) q.ne_bot⟩
  letI : q.asIdeal.LiesOver p.asIdeal := by
    change q.asIdeal.LiesOver (q.asIdeal.under (𝓞 ℚ))
    infer_instance
  let w := FinitePlace.equivHeightOneSpectrum.symm p
  refine ⟨w, ?_⟩
  intro z
  have he : FinitePlace.equivHeightOneSpectrum.symm q = v :=
    FinitePlace.mk_maximalIdeal v
  have restrict : v (algebraMap ℚ F z) = (w z) ^ groupRankDegree v := by
    unfold groupRankDegree
    rw [Real.rpow_natCast]
    exact (congrArg (fun u : FinitePlace F => u (algebraMap ℚ F z)) he.symm).trans
      (FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap p q z)
  rw [groupRankAbs, restrict, ← Real.rpow_mul (NonnegHomClass.apply_nonneg w z),
    mul_inv_cancel₀ (groupRankDegree_pos v).ne', Real.rpow_one]

#print axioms groupRankAbs_rat
end Q484.Local
