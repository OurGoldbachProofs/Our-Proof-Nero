import Q484.Crystal.Preparation

namespace Q484.Crystal

variable {A K : Type*} [CommRing A] [NormedField K] [CompleteSpace K]

/-- Evaluation inside the open unit disc for a bounded coefficient map. -/
theorem series_evaluation (i : A →+* K) (hb : ∀ a, ‖i a‖ ≤ 1)
    (z : K) (hz : ‖z‖ < 1) :
    ∃ f : PowerSeries A →+* K, f PowerSeries.X = z ∧
      ∀ s : PowerSeries A, HasSum (fun n : ℕ => i (s.coeff n) * z ^ n) (f s) := by
  have hs (s : PowerSeries A) : Summable (fun n : ℕ => ‖i (s.coeff n) * z ^ n‖) := by
    simpa only [PowerSeries.coeff_map] using
      prep_summable (s.map i) 1 (fun n => by rw [PowerSeries.coeff_map]; exact hb _) z hz
  let f : PowerSeries A →+* K := {
    toFun := fun s => ∑' n : ℕ, i (s.coeff n) * z ^ n
    map_zero' := by simp
    map_one' := by
      apply HasSum.tsum_eq
      refine (hasSum_ite_eq (0 : ℕ) (1 : K)).congr_fun ?_
      intro n
      by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]
    map_add' := by
      intro s t
      simp only [map_add, add_mul]
      exact (hs s).of_norm.tsum_add (hs t).of_norm
    map_mul' := by
      intro s t
      rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hs s) (hs t)]
      apply tsum_congr
      intro n
      rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      have hn : ij.1 + ij.2 = n := by simpa using hij
      rw [map_mul, ← hn, pow_add]
      ring
  }
  refine ⟨f, ?_, fun s => (hs s).of_norm.hasSum⟩
  change (∑' n : ℕ, i (PowerSeries.coeff n PowerSeries.X) * z ^ n) = z
  apply HasSum.tsum_eq
  refine (hasSum_ite_eq (1 : ℕ) z).congr_fun ?_
  intro n
  by_cases hn : n = 1 <;> simp [PowerSeries.coeff_X, hn]

end Q484.Crystal
