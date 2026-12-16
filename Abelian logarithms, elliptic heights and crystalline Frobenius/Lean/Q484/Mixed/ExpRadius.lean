import Q484.Mixed.RationalNorm

namespace Q484.Mixed

open NormedSpace
open scoped NNReal ENNReal

variable {F : Type*} [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F]
  {p : ℕ}

/-- Legendre's bound controls the factorial denominators in the receiving disk. -/
theorem factorial_norm_ge_pow (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hrp : r ^ (p - 1) ≤ ‖(p : F)‖)
    (n : ℕ) : r ^ n ≤ ‖(n.factorial : F)‖ := by
  by_cases hn : n = 0
  · simp [hn]
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.factorial_ne_zero n) p hp.ne_one
  have hf : FiniteMultiplicity p n.factorial :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.factorial_pos n⟩
  have he' : e ≤ multiplicity p n.factorial :=
    hf.pow_dvd_iff_le_multiplicity.mp ⟨m, he⟩
  have hle : (p - 1) * e ≤ n :=
    (Nat.mul_le_mul_left _ he').trans (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hn).le
  calc
    r ^ n ≤ r ^ ((p - 1) * e) := pow_le_pow_of_le_one hr hr1 hle
    _ = (r ^ (p - 1)) ^ e := pow_mul _ _ _
    _ ≤ ‖(p : F)‖ ^ e := pow_le_pow_left₀ (pow_nonneg hr _) hrp e
    _ = ‖(n.factorial : F)‖ := by
      rw [he, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow,
        coprime_natCast_norm hsmall (hp.coprime_iff_not_dvd.mpr hm), mul_one]

/-- In the usual normalization this includes the radius p^(-1/(p-1)). -/
theorem expSeries_radius_ge_of_pow (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1)
    {r : ℝ≥0} (hr1 : (r : ℝ) ≤ 1) (hrp : (r : ℝ) ^ (p - 1) ≤ ‖(p : F)‖) :
    (r : ℝ≥0∞) ≤ (expSeries F F).radius := by
  apply (expSeries F F).le_radius_of_bound 1
  intro n
  rw [expSeries_eq_ofScalars, FormalMultilinearSeries.ofScalars_norm, norm_inv]
  have hpos : 0 < ‖(n.factorial : F)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [inv_mul_le_iff₀ hpos, mul_one]
  exact factorial_norm_ge_pow hp hsmall r.2 hr1 hrp n

theorem expSeries_radius_ge_prime (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1) :
    (↑‖(p : F)‖₊ : ℝ≥0∞) ≤ (expSeries F F).radius := by
  refine expSeries_radius_ge_of_pow hp hsmall (r := ‖(p : F)‖₊) ?_ ?_
  · exact hsmall.le
  change ‖(p : F)‖ ^ (p - 1) ≤ ‖(p : F)‖
  have he : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.one_lt
  simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg (p : F)) hsmall.le he

theorem expSeries_radius_pos_prime (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1) :
    0 < (expSeries F F).radius := by
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp' : 0 < ‖(p : F)‖₊ := nnnorm_pos.mpr hp0
  exact lt_of_lt_of_le (ENNReal.coe_pos.mpr hp') (expSeries_radius_ge_prime hp hsmall)

theorem mem_expSeries_ball (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1)
    {x : F} (hx : ‖x‖ < ‖(p : F)‖) :
    x ∈ Metric.eball (0 : F) (expSeries F F).radius := by
  rw [Metric.mem_eball, edist_zero_right]
  exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (show ‖x‖₊ < ‖(p : F)‖₊ from hx))
    (expSeries_radius_ge_prime hp hsmall)

end Q484.Mixed
