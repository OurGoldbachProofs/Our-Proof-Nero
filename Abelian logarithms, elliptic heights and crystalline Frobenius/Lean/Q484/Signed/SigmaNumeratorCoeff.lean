import Q484.Signed.SigmaNumerator

namespace Q484.Signed
open PowerSeries

variable {K ι : Type*} [NormedField K] (s : Finset ι) (l : K) (t : ι → K)
  (source : PowerSeries K)

private theorem sigmaNumerator_expand :
    ∃ A : PowerSeries K,
      (∏ i ∈ s, (1 + X ^ 2 * (source - C (t i)))) = 1 + X ^ 2 * A ∧
      constantCoeff A = ∑ i ∈ s, (constantCoeff source - t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨A, he, ha⟩ := ih
    refine ⟨source - C (t i) + A + X ^ 2 * (source - C (t i)) * A, ?_, ?_⟩
    · rw [Finset.prod_insert hi, he]
      ring
    · simp [Finset.sum_insert hi, ha]

theorem sigmaNumerator_constant : constantCoeff (sigmaNumerator s l t source) = l ^ 2 := by
  obtain ⟨A, he, _⟩ := sigmaNumerator_expand s t source
  simp [sigmaNumerator, he]

theorem sigmaNumerator_coeff_one : coeff 1 (sigmaNumerator s l t source) = 0 := by
  obtain ⟨A, he, _⟩ := sigmaNumerator_expand s t source
  rw [sigmaNumerator, he, coeff_C_mul, map_add, coeff_one, coeff_X_pow_mul']
  simp

theorem sigmaNumerator_coeff_two :
    coeff 2 (sigmaNumerator s l t source) =
      l ^ 2 * ∑ i ∈ s, (constantCoeff source - t i) := by
  obtain ⟨A, he, ha⟩ := sigmaNumerator_expand s t source
  rw [sigmaNumerator, he, coeff_C_mul, map_add, coeff_one, coeff_X_pow_mul']
  simp [coeff_zero_eq_constantCoeff, ha]

end Q484.Signed
