import Q484.Mixed.AnalyticDisk
import Q484.Mixed.DivisionDisk

namespace Q484.Mixed
open NormedSpace
open scoped NNReal ENNReal

theorem receiving_power {L : Type*} [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [IsUltrametricDist L] {p N : ℕ} (hp : p.Prime)
    (hsmall : ‖(p : L)‖ < 1) {r : ℝ} (hr : 0 < r)
    (hrp : r ^ (p - 1) ≤ ‖(p : L)‖) {v : L} (hv : ‖v‖ < r)
    (hN : ¬ p ∣ N) (j : ℕ) (a : ℤ) :
    exp (((j : L) / (N : L)) * v) ^ a =
      exp (((j : L) / (N : L)) * ((a : L) * v)) := by
  have hr1 : r ≤ 1 := by
    by_contra! h
    exact (not_lt.mpr (one_le_pow₀ h.le)) (hrp.trans_lt hsmall)
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hv' : ‖v‖ₑ < (expSeries L L).radius :=
    lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (show ‖v‖₊ < R from hv))
      (expSeries_radius_ge_of_pow hp hsmall (r := R) hr1 hrp)
  let d := j • expDiskDiv hp hsmall hN ⟨v, hv'⟩
  have hd : (d : L) = (j : L) / (N : L) * v := by
    change j • (v / (N : L)) = _
    rw [nsmul_eq_mul]
    ring
  let f := analyticDiskExp (expDisk hp hsmall) (expDisk_bound hp hsmall)
  have he : (f d).toMul ^ a = (f (a • d)).toMul :=
    congrArg Additive.toMul (map_zsmul f a d).symm
  have hh := congrArg (fun u : Lˣ => (u : L)) he
  change (((f d).toMul ^ a : Lˣ) : L) = ((f (a • d)).toMul : L) at hh
  rw [Units.val_zpow_eq_zpow_val] at hh
  change exp (d : L) ^ a = exp (a • (d : L)) at hh
  rw [hd, zsmul_eq_mul, mul_left_comm (a : L)] at hh
  exact hh

end Q484.Mixed

