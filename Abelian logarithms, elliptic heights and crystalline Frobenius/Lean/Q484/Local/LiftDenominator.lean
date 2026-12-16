import Mathlib

namespace Q484.Local

variable {K : Type*} [Field K] [NumberField K]

/-- Lines 1000–1015. The inputs are the integral approximants to the two
scaled factors supplied by FW Lemma 5.2. The index v may include frequencies,
and the inner dimension can vary with v, including rank zero. -/
theorem lift_common_denominator {V I : Type*} {H : V → Type*}
    [∀ v, Fintype (H v)] (p e : ℕ) (hp : 0 < p)
    (A : ∀ v, Matrix I (H v) K) (B : ∀ v, Matrix (H v) I K)
    (ha : ∀ v i k, IsIntegral ℤ (A v i k))
    (hb : ∀ v k j, IsIntegral ℤ (B v k j)) :
    ∀ v i j, IsIntegral ℤ ((p : K) ^ (2 * e) *
      (∑ k, A v i k / (p : K) ^ e * (B v k j / (p : K) ^ e))) := by
  classical
  intro v i j
  have hn : (p : K) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne')
  rw [Finset.mul_sum]
  suffices ∀ s : Finset (H v), IsIntegral ℤ (∑ k ∈ s, (p : K) ^ (2 * e) *
      (A v i k / (p : K) ^ e * (B v k j / (p : K) ^ e))) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isIntegral_zero
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    refine IsIntegral.add ?_ ih
    rw [two_mul, pow_add, div_mul_div_comm, mul_comm _ (_ / _),
      div_mul_cancel₀ _ (mul_ne_zero hn hn)]
    exact (ha v i k).mul (hb v k j)

/-- Summing integral linear combinations of entries across places still
uses the same denominator, without a factor for the number of places. -/
theorem lift_weighted_sum_denominator {V : Type*} (s : Finset V)
    (p e : ℕ) (a x : V → K) (ha : ∀ v, IsIntegral ℤ (a v))
    (hx : ∀ v, IsIntegral ℤ ((p : K) ^ (2 * e) * x v)) :
    IsIntegral ℤ ((p : K) ^ (2 * e) * ∑ v ∈ s, a v * x v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, mul_zero]
    exact isIntegral_zero
  | @insert v s hv ih =>
    rw [Finset.sum_insert hv, mul_add, mul_left_comm _ (a v)]
    exact ((ha v).mul (hx v)).add ih

end Q484.Local
