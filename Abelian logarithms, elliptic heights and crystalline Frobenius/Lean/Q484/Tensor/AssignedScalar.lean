import Q484.Spectral.GaussianDigits

namespace Q484.Tensor
open Q484.Spectral Polynomial

theorem assignedScalar (z : ℂ) (N shift k : ℕ) (hz : ‖z‖ ≤ 2^k) (hs : shift ≤ N) :
    ∃ q : GaussianInt[X], q.natDegree ≤ N-shift+k+1 ∧
      gaussianMass q ≤ 2*((N-shift+k+1 : ℕ) : ℝ) ∧
      (z = 0 → q = 0) ∧
      ‖z - gaussianEval gaussianPlus N 2 q * (2 : ℂ)^shift‖ ≤ 1/2^(N-shift) := by
  by_cases h : z = 0
  · subst z
    refine ⟨0, ?_, ?_, fun _ => rfl, ?_⟩ <;>
      simp [gaussianMass, gaussianEval] <;> positivity
  obtain ⟨q, hd, hm, _, he⟩ := gaussianApproximation z (N-shift) k hz
  refine ⟨q, hd, hm, fun e => (h e).elim, ?_⟩
  have hpow : (2 : ℂ)^N = 2^(N-shift)*2^shift := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  have hval : gaussianEval gaussianPlus N 2 q * (2 : ℂ)^shift =
      gaussianEval gaussianPlus (N-shift) 2 q := by
    simp only [gaussianEval, zpow_neg, zpow_natCast, hpow]
    field_simp
  rw [hval]
  exact he

theorem assignedScalars {Ω : Type} (weight : Ω → ℂ) (l m r : Ω → ℕ)
    (s t N b k : ℕ) (hz : ∀ i, ‖weight i‖ ≤ 2^k)
    (hN : ∀ i, t*(l i+s*m i+r i)+b ≤ N) :
    ∃ q : Ω → GaussianInt[X],
      (∀ i, ‖weight i - gaussianEval gaussianPlus N 2 (q i) *
        (2 : ℂ)^(t*(l i+s*m i+r i))‖ ≤ 1/2^b) ∧
      (∀ i, (q i).natDegree ≤ N-t*(l i+s*m i+r i)+k+1) ∧
      (∀ i, gaussianMass (q i) ≤ 2*((N-t*(l i+s*m i+r i)+k+1 : ℕ) : ℝ)) ∧
      (∀ i, weight i = 0 → q i = 0) := by
  choose q hd hm hzero he using fun i =>
    assignedScalar (weight i) N (t*(l i+s*m i+r i)) k (hz i)
      ((Nat.le_add_right _ b).trans (hN i))
  refine ⟨q, fun i => (he i).trans ?_, hd, hm, hzero⟩
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by have := hN i; omega))

theorem assignedScalarAny (z : ℂ) (N shift k : ℕ) (hz : ‖z‖ ≤ 2^k) :
    ∃ q : GaussianInt[X], q.natDegree ≤ N+k+1 ∧
      gaussianMass q ≤ 2*((N+k+1 : ℕ) : ℝ) ∧
      (z = 0 → q = 0) ∧
      ‖z - gaussianEval gaussianPlus N 2 q * (2 : ℂ)^shift‖ ≤ 2^shift/2^N := by
  have hs : ‖z / (2 : ℂ)^shift‖ ≤ 2^k := by
    rw [norm_div, norm_pow, Complex.norm_ofNat]
    exact (div_le_self (norm_nonneg z) (one_le_pow₀ (by norm_num))).trans hz
  obtain ⟨q, hd, hm, hzero, he⟩ :=
    assignedScalar (z / (2 : ℂ)^shift) N 0 k hs (Nat.zero_le _)
  simp only [Nat.sub_zero, pow_zero, mul_one] at hd hm he
  refine ⟨q, hd, hm, fun h => hzero (by rw [h, zero_div]), ?_⟩
  have hval : z - gaussianEval gaussianPlus N 2 q * (2 : ℂ)^shift =
      (z / (2 : ℂ)^shift - gaussianEval gaussianPlus N 2 q) * (2 : ℂ)^shift := by
    rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))]
  rw [hval, norm_mul, norm_pow, Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ 2^shift)).trans
    (by rw [div_mul_eq_mul_div, one_mul])

end Q484.Tensor
