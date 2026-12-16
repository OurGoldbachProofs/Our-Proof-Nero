import Q484.Mixed.DivisionDisk
import Q484.Geometry.LocalNorm

namespace Q484.Mixed

open NormedSpace
open scoped NNReal ENNReal

variable (p : ℕ) [hp : Fact p.Prime] (L : Type*) [NontriviallyNormedField L]
    [CharZero L] [NormedAlgebra ℚ_[p] L]

theorem receiving_radius_exists :
    ∃ r : ℝ, 0 < r ∧ r ^ (p - 1) < ‖(p : L)‖ := by
  have hpos : 0 < ‖(p : L)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  obtain ⟨r, hr, hrp⟩ := exists_between hpos
  refine ⟨r, hr, lt_of_le_of_lt ?_ hrp⟩
  have he : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have h1 := hrp.trans (Q484.Geometry.local_norm p L).2.2.1
  simpa only [pow_one] using pow_le_pow_of_le_one hr.le h1.le he

theorem receiving_radius_rows {r : ℝ} (hr : 0 < r) (hrp : r ^ (p - 1) ≤ ‖(p : L)‖)
    {v : L} (hv : ‖v‖ < r) {N : ℕ} (hn : ¬ p ∣ N) :
    ∀ j : ℕ, ‖((j : L) / (N : L)) * v‖ < r ∧
      ‖((j : L) / (N : L)) * v‖ₑ < (expSeries L L).radius := by
  obtain ⟨hu, _, hsmall, hi⟩ := Q484.Geometry.local_norm p L
  letI : IsUltrametricDist L := hu
  have h1 : r ≤ 1 := by
    by_contra! h
    exact (hrp.trans_lt hsmall).not_ge (one_le_pow₀ h.le)
  have hrad := expSeries_radius_ge_of_pow hp.out hsmall (r := ⟨r, hr.le⟩) h1 hrp
  intro j
  have hrow : ‖((j : L) / (N : L)) * v‖ < r := by
    rw [norm_mul, norm_div, norm_natCast_of_not_dvd hp.out hsmall hn, div_one]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) (hi j)) hv
  exact ⟨hrow, lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr
    (show ‖((j : L) / (N : L)) * v‖₊ < (⟨r, hr.le⟩ : ℝ≥0) from hrow)) hrad⟩

end Q484.Mixed
