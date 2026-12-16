import Q484.Readout.Word

namespace Q484.Readout

open MvPolynomial

/-- Lines 1330–1334. The ordered-coordinate coefficients are rational and
can be chosen before choosing any characteristic-zero evaluation field. -/
theorem homogeneous_word_expansion {σ : Type} [Fintype σ] [DecidableEq σ]
    {k : ℕ} (f : MvPolynomial σ ℚ) (hf : f.IsHomogeneous k) :
    ∃ c : (Fin k → σ) → ℚ, ∀ (K : Type) [Field K] [CharZero K] (z : σ → K),
      aeval z f = ∑ w, (c w : K) * ∏ i, z (w i) := by
  unfold IsHomogeneous at hf
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero =>
      refine ⟨fun _ => 0, ?_⟩
      intro K _ _ z
      simp
  | add p q _ _ hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      refine ⟨fun w => a w + b w, ?_⟩
      intro K _ _ z
      rw [map_add, ha K z, hb K z]
      simp only [Rat.cast_add, add_mul, Finset.sum_add_distrib]
  | monomial d r hd =>
      have hdeg : d.degree = k := by
        rw [Finsupp.degree_eq_weight_one]
        exact hd
      obtain ⟨w, hw⟩ := exists_monomial_word d hdeg
      refine ⟨fun u => if u = w then r else 0, ?_⟩
      intro K _ _ z
      rw [aeval_monomial, hw K z, Finset.sum_eq_single w]
      · simp
      · intro u _ hne
        simp [hne]
      · simp

end Q484.Readout
