import Q484.Tensor.Tests
import Q484.MovingCompare.BasisTile

namespace Q484.CompareFull
open Q484.Tensor Q484.Stopping Q484.MovingCompare Filter Asymptotics
open scoped Classical

/-- The index and lattice tests imply the budget uniformly at each level.
The cutoff depends only on the common envelope and the two fixed dimensions. -/
theorem testBudget {d k : ℕ} (hd : 0 < d) (hk : 0 < k) {b D : ℕ → ℝ}
    (hb : ∀ᶠ i in atTop, 1 ≤ b i)
    (hlog : (fun i => Real.log (b i)) =o[atTop] (fun i => Real.log (D i)))
    (hD : Tendsto D atTop atTop) :
    ∀ᶠ i in atTop, ∀ (N : ℕ) (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
      (W : Submodule ℚ ((Fin k → Fin d) → ℚ)) (w : ℕ), 0 < w →
      ∀ v : Module.Basis (Fin w) ℤ (lattice W), (∀ j, ‖(v j).val‖ ≤ b i) →
      D i ≤ ((S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index : ℝ) →
      satisfies S (D i) (1/2) W := by
  have hdim : 0 < d^k := pow_pos hd _
  filter_upwards [hb, hD.eventually (eventually_ge_atTop 1),
    hlog.bound (by positivity : 0 < 1 / (4 * ((d^k : ℕ) : ℝ)))]
    with i hb' hD' hlog'
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hD'),
    abs_of_nonneg (Real.log_nonneg hb')] at hlog'
  intro N S W w hw v hv hi
  refine ⟨w, hw, v, ?_⟩
  let e : (Fin k → Fin d) ≃ Fin (d^k) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
  let x := fun j : Fin w => fun r => (v j).val (e.symm r)
  have hn (j : Fin w) : ‖x j‖ = ‖(v j).val‖ := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        fun r => norm_le_pi_norm (v j).val (e.symm r)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro r
      simpa [x] using norm_le_pi_norm (x j) (e r)
  have hx (j : Fin w) : x j ≠ 0 := by
    intro hz
    apply v.ne_zero j
    apply Subtype.ext
    funext r
    simpa [x] using congrFun hz (e r)
  have h := test_product_budget hdim hk (lattice_width v) x hx (zero_lt_one.trans_le hb')
    (fun j => (hn j).le.trans (hv j)) hD' hi hlog'
  simpa only [hn, Q484.MovingCompare.exponent] using h

end Q484.CompareFull
