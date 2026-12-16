import Q484.Signed.SigmaEven

namespace Q484.Signed
open PowerSeries

variable {L : Type*} [Field L] [CharZero L]

omit [CharZero L] in
private theorem sigma_odd_product_at (n : ℕ) (hn : Odd n) (f g : PowerSeries L)
    (hf : ∀ i ≤ n, Even i → coeff i f = 0)
    (hg : ∀ j ≤ n, Even j → coeff j g = 0) :
    coeff n (f * g) = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  have hs : i + j = n := by simpa using hij
  rw [Nat.odd_iff] at hn
  by_cases hi : Even i
  · exact mul_eq_zero_of_left (hf i (by omega) hi) _
  · rw [Nat.even_iff] at hi
    exact mul_eq_zero_of_right _ (hg j (by omega) (by rw [Nat.even_iff]; omega))

private theorem sigma_coeff_step (f : PowerSeries L) (n : ℕ)
    (h : coeff n (derivative f) = 0) : coeff (n+1) f = 0 := by
  rw [coeff_derivative] at h
  exact (mul_eq_zero.mp h).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)

theorem sigma_ode_parity (a₂ a₄ a₆ : L) (t w : PowerSeries L)
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0)
    (dt : derivative t = 1 - C a₂ * t^2 - C (2*a₄) * (t*w) - C (3*a₆) * w^2)
    (dw : derivative w = C (3:L)*t^2 + C (2*a₂)*(t*w) + C a₄*w^2) :
    (∃ u, t = X*u ∧ sigmaEven u ∧ constantCoeff u = 1) ∧
      (∀ n : ℕ, Even n → coeff n w = 0) := by
  have both (n : ℕ) (hn : Even n) : coeff n t = 0 ∧ coeff n w = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simpa [coeff_zero_eq_constantCoeff] using And.intro ht hw
      | succ n =>
        have ho : Odd n := by rw [Nat.odd_iff]; rw [Nat.even_iff] at hn; omega
        have hn0 : n ≠ 0 := by rw [Nat.odd_iff] at ho; omega
        have ht' (i : ℕ) (hi : i ≤ n) (he : Even i) := (ih i (by omega) he).1
        have hw' (i : ℕ) (hi : i ≤ n) (he : Even i) := (ih i (by omega) he).2
        have h₁ := sigma_odd_product_at n ho t t ht' ht'
        have h₂ := sigma_odd_product_at n ho t w ht' hw'
        have h₃ := sigma_odd_product_at n ho w w hw' hw'
        constructor
        · apply sigma_coeff_step
          rw [dt]
          simp only [map_sub, pow_two, coeff_C_mul, h₁, h₂, h₃, mul_zero, sub_zero]
          simp [coeff_one, hn0, Ne.symm hn0]
        · apply sigma_coeff_step
          rw [dw]
          simp only [map_add, pow_two, coeff_C_mul, h₁, h₂, h₃, mul_zero, add_zero]
  let u : PowerSeries L := PowerSeries.mk fun n => coeff (n+1) t
  refine ⟨⟨u, ?_, ?_, ?_⟩, fun n hn => (both n hn).2⟩
  · ext n
    cases n with
    | zero => simp [ht]
    | succ n => rw [coeff_succ_X_mul]; simp [u]
  · intro n hn
    have he : Even (n+1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at hn; omega
    simpa [u] using (both (n+1) he).1
  · have h : constantCoeff (derivative t) = 1 := by simp [dt, ht, hw]
    rw [← coeff_zero_eq_constantCoeff, coeff_derivative] at h
    rw [← coeff_zero_eq_constantCoeff]
    simpa [u] using h

end Q484.Signed
