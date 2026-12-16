import Q484.Signed.SigmaBernardiSeries
import Q484.Signed.SigmaEven

namespace Q484.Signed

open PowerSeries

variable {K : Type*} [Field K] [CharZero K]

private theorem bernardi_even_unit {x u : PowerSeries K} (hx : sigmaEven x)
    (hu : derivative u = u * bernardiPrimitive (-x)) : sigmaEven u := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rw [Nat.odd_iff] at hn
    cases n with
    | zero => omega
    | succ k =>
      have h := congrArg (coeff k) hu
      rw [coeff_derivative, coeff_mul] at h
      have hnz : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      refine (mul_eq_zero.mp (show coeff (k+1) u * ((k : K) + 1) = 0 from ?_)).resolve_right hnz
      rw [h]
      apply Finset.sum_eq_zero
      rintro ⟨i,j⟩ hij
      have he : i + j = k := by simpa using hij
      change coeff i u * coeff j (bernardiPrimitive (-x)) = 0
      by_cases hi : Odd i
      · rw [ih i (by omega) hi, zero_mul]
      rw [Nat.odd_iff] at hi
      cases j with
      | zero => simp [coeff_zero_eq_constantCoeff]
      | succ j =>
        have hj : Odd j := by rw [Nat.odd_iff]; omega
        simp [bernardiPrimitive, hx j hj]

theorem bernardi_series_factor {x : PowerSeries K} (hx : sigmaEven x) :
    ∃ g : PowerSeries K, bernardiSeries x = X * g ∧ sigmaEven g ∧ constantCoeff g = 1 := by
  let t := bernardiPrimitive (bernardiPrimitive (-x))
  have ht : constantCoeff t = 0 := by simp [t]
  have hs := HasSubst.of_constantCoeff_zero' ht
  refine ⟨subst t (PowerSeries.exp K), rfl, bernardi_even_unit hx ?_, ?_⟩
  · rw [derivative_subst hs, derivative_exp]
    simp only [t, bernardiPrimitive_derivative]
  · have hz : constantCoeff (subst t (PowerSeries.exp K - 1) : PowerSeries K) = 0 :=
      constantCoeff_subst_eq_zero ht _ (by simp [constantCoeff_exp])
    rw [← coe_substAlgHom hs, map_sub, map_one, map_sub, map_one, sub_eq_zero,
      coe_substAlgHom hs] at hz
    exact hz

theorem bernardi_scaled_factor {x : PowerSeries K} (hx : sigmaEven x) (l : K) :
    ∃ f : PowerSeries K, subst (C l * X) (bernardiSeries x) = X * f ∧
      sigmaEven f ∧ constantCoeff f = l := by
  obtain ⟨g, hg, he, hc⟩ := bernardi_series_factor hx
  refine ⟨C l * rescale l g, ?_, ?_, ?_⟩
  · rw [← PowerSeries.smul_eq_C_mul, ← rescale_eq_subst, hg, map_mul, rescale_X]
    ring
  · intro n hn
    rw [coeff_C_mul, coeff_rescale, he n hn, mul_zero, mul_zero]
  · rw [map_mul, constantCoeff_C, ← coeff_zero_eq_constantCoeff, coeff_rescale,
      coeff_zero_eq_constantCoeff, hc, pow_zero, one_mul, mul_one]

end Q484.Signed
