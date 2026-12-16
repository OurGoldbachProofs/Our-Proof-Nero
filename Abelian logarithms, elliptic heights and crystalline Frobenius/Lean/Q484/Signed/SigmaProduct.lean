import Mathlib

namespace Q484.Signed
open PowerSeries
open scoped BigOperators

variable {K : Type*} [NormedField K]

def SeriesValue (x : K) (A : PowerSeries K) (a : K) : Prop :=
  HasSum (fun n : ℕ => coeff n A * x ^ n) a ∧
    Summable (fun n : ℕ => ‖coeff n A * x ^ n‖)

variable {x a b : K} {A B : PowerSeries K}

theorem SeriesValue.X_pow (x : K) (m : ℕ) : SeriesValue x (X ^ m) (x ^ m) := by
  constructor
  · convert hasSum_single m (f := fun n : ℕ => coeff n (X ^ m : PowerSeries K) * x ^ n)
      (by intro n hn; simp [coeff_X_pow, hn]) using 1
    simp [coeff_X_pow]
  · exact (hasSum_single m (by intro n hn; simp [coeff_X_pow, hn])).summable

theorem SeriesValue.cancel_X_pow {m : ℕ} (hx : x ≠ 0)
    (h : SeriesValue x (A * X ^ m) (a * x ^ m)) : SeriesValue x A a := by
  have hn := pow_ne_zero m hx
  have hz : ∑ i ∈ Finset.range m, coeff i (A * X ^ m) * x ^ i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [coeff_mul_X_pow', ite_eq_right (not_le.mpr (Finset.mem_range.mp hi)), zero_mul]
  have hs := (hasSum_nat_add_iff' m).mpr h.1
  rw [hz, sub_zero] at hs
  have ht := (summable_nat_add_iff m).mpr h.2
  constructor
  · simpa only [coeff_mul_X_pow, pow_add, ← mul_assoc, mul_div_cancel_right₀ _ hn]
      using hs.div_const (x ^ m)
  · simpa only [coeff_mul_X_pow, pow_add, ← mul_assoc, norm_mul,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hn)] using ht.div_const ‖x ^ m‖

variable [CompleteSpace K]

theorem SeriesValue.mul (ha : SeriesValue x A a) (hb : SeriesValue x B b) :
    SeriesValue x (A * B) (a * b) := by
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm ha.2 hb.2
  have hv : Summable (fun n : ℕ => ‖coeff n (A * B) * x ^ n‖) := by
    refine hs.congr ?_
    intro n
    apply congrArg norm
    rw [coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have h : p.1 + p.2 = n := by simpa using hp
    rw [← h, pow_add]
    ring
  refine ⟨?_, hv⟩
  rw [← ha.1.tsum_eq, ← hb.1.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha.2 hb.2]
  refine hs.of_norm.hasSum.congr_fun ?_
  intro n
  rw [coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have h : p.1 + p.2 = n := by simpa using hp
  rw [← h, pow_add]
  ring

theorem SeriesValue.pow (ha : SeriesValue x A a) (m : ℕ) :
    SeriesValue x (A ^ m) (a ^ m) := by
  induction m with
  | zero => simpa using SeriesValue.X_pow x 0
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul ha

theorem sigma_product_values {F G N : PowerSeries K} {R S s : K} {n : ℕ}
    (hx : x ≠ 0) (he : B * X ^ (2*n-2) = N * G ^ (2*n))
    (hN : SeriesValue x N (R * x ^ (2*n-2)))
    (hG : SeriesValue x G s) (hF : SeriesValue x F S) :
    SeriesValue x (F^2) (S^2) ∧ SeriesValue x B (R * s^(2*n)) := by
  refine ⟨hF.pow 2, SeriesValue.cancel_X_pow (m := 2*n-2) hx ?_⟩
  rw [he, mul_right_comm R]
  exact hN.mul (hG.pow (2*n))

end Q484.Signed

