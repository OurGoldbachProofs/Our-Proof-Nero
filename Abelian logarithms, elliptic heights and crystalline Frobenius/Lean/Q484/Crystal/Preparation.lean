import Q484.Crystal.Deformation

namespace Q484.Crystal

variable {K : Type*} [NormedField K]

theorem prep_summable (u : PowerSeries K) (B : ℝ)
    (hu : ∀ i, ‖u.coeff i‖ ≤ B) (z : K) (hz : ‖z‖ < 1) :
    Summable (fun i : ℕ => ‖u.coeff i * z ^ i‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left B)
  intro i
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hu i) (pow_nonneg (norm_nonneg _) _)

variable [CompleteSpace K]

theorem preparation_eval (s u : PowerSeries K) (P : Polynomial K)
    (h : s - PowerSeries.X = u * (P : PowerSeries K))
    (B : ℝ) (hs : ∀ i, ‖s.coeff i‖ ≤ B) (hu : ∀ i, ‖u.coeff i‖ ≤ B)
    (z : K) (hz : ‖z‖ < 1) :
    HasSum (fun i : ℕ => s.coeff i * z ^ i)
      (z + (∑' i : ℕ, u.coeff i * z ^ i) * P.eval z) := by
  have htail : ∀ i ∉ Finset.range (P.natDegree + 1), P.coeff i * z ^ i = 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i), zero_mul]
  have hp : HasSum (fun i : ℕ => P.coeff i * z ^ i) (P.eval z) := by
    rw [Polynomial.eval_eq_sum_range]
    exact hasSum_sum_of_ne_finset_zero htail
  have hpn : Summable (fun i : ℕ => ‖P.coeff i * z ^ i‖) :=
    summable_of_ne_finset_zero (s := Finset.range (P.natDegree + 1))
      (fun i hi => by rw [htail i hi, norm_zero])
  have hx : HasSum (fun i : ℕ => PowerSeries.coeff i (PowerSeries.X : PowerSeries K) * z ^ i) z := by
    refine (hasSum_ite_eq (1 : ℕ) z).congr_fun ?_
    intro i
    by_cases hi : i = 1 <;> simp [PowerSeries.coeff_X, hi]
  have hsum := (prep_summable s B hs z hz).of_norm.hasSum
  have hprod := (hsum.sub hx).tsum_eq
  rw [← hp.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (prep_summable u B hu z hz) hpn]
  convert hsum using 1
  have he : (∑' n : ℕ, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      u.coeff ij.1 * z ^ ij.1 * (P.coeff ij.2 * z ^ ij.2)) =
      (∑' i : ℕ, s.coeff i * z ^ i) - z := by
    refine Eq.trans ?_ hprod
    apply tsum_congr
    intro n
    change _ = s.coeff n * z ^ n - PowerSeries.coeff n PowerSeries.X * z ^ n
    rw [← sub_mul, ← map_sub, h, PowerSeries.coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have hn : ij.1 + ij.2 = n := by simpa using hij
    rw [Polynomial.coeff_coe, ← hn, pow_add]
    ring
  rw [he]; abel

theorem preparation_fixed_point [IsAlgClosed K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (P : Polynomial K) (hm : P.Monic) (hd : P.natDegree ≠ 0)
    (hc : ∀ i < P.natDegree, ‖P.coeff i‖ < 1)
    (s u : PowerSeries K) (h : s - PowerSeries.X = u * (P : PowerSeries K))
    (B : ℝ) (hs : ∀ i, ‖s.coeff i‖ ≤ B) (hu : ∀ i, ‖u.coeff i‖ ≤ B) :
    ∃ z : K, ‖z‖ < 1 ∧ P.IsRoot z ∧ HasSum (fun i : ℕ => s.coeff i * z ^ i) z :=
  deformation_fixed_point ultra P hm hd hc s (fun z => ∑' i : ℕ, u.coeff i * z ^ i)
    (preparation_eval s u P h B hs hu)

end Q484.Crystal

