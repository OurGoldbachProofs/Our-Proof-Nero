import Q484.Mixed.ReceivingPower
import Q484.Mixed.ExpRadius

namespace Q484.Mixed
open NormedSpace
open scoped NNReal ENNReal

/-- The receiving disk controls all integral characters uniformly, including
negative exponents and the empty torus. -/
theorem exp_monomial {L T : Type*} [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [IsUltrametricDist L] [Fintype T] {p N : ℕ}
    (hp : p.Prime) (hsmall : ‖(p : L)‖ < 1) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hrp : r ^ (p - 1) ≤ ‖(p : L)‖)
    (w : T → L) (hw : ∀ i, ‖w i‖ ≤ r / 2) (a : T → ℤ)
    (hN : ¬ p ∣ N) (j : ℕ) :
    ‖((j : L) / (N : L)) * ∑ i, (a i : L) * w i‖ ≤ r / 2 ∧
      ∏ i, exp (((j : L) / (N : L)) * w i) ^ a i =
        exp (((j : L) / (N : L)) * ∑ i, (a i : L) * w i) := by
  classical
  have hrad := expSeries_radius_ge_of_pow hp hsmall (r := ⟨r, hr.le⟩) hr1 hrp
  have hball {v : L} (hv : ‖v‖ ≤ r / 2) :
      v ∈ Metric.eball (0 : L) (expSeries L L).radius := by
    rw [Metric.mem_eball, edist_zero_right]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr
      (show ‖v‖₊ < (⟨r, hr.le⟩ : ℝ≥0) from hv.trans_lt (half_lt_self hr))) hrad
  have hi (i : T) : ‖((j : L) / (N : L)) * ((a i : L) * w i)‖ ≤ r / 2 := by
    rw [norm_mul, norm_div, coprime_natCast_norm hsmall
      (hp.coprime_iff_not_dvd.mpr hN), div_one, norm_mul]
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (IsUltrametricDist.norm_natCast_le_one L j)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one L
        (a i))).trans (hw i))
  suffices hs : ∀ s : Finset T,
      ‖((j : L) / (N : L)) * ∑ i ∈ s, (a i : L) * w i‖ ≤ r / 2 ∧
      ∏ i ∈ s, exp (((j : L) / (N : L)) * w i) ^ a i =
        exp (((j : L) / (N : L)) * ∑ i ∈ s, (a i : L) * w i) from hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, mul_zero, norm_zero, Finset.prod_empty, exp_zero]
    exact ⟨(half_pos hr).le, rfl⟩
  | @insert i s his ih =>
    rw [Finset.sum_insert his, mul_add, Finset.prod_insert his]
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hi i) ih.1), ?_⟩
    rw [receiving_power hp hsmall hr hrp ((hw i).trans_lt (half_lt_self hr)) hN j (a i),
      ih.2, exp_add_of_mem_ball (hball (hi i)) (hball ih.1)]

end Q484.Mixed
