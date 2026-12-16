import Q484.Crystal.TraceLaurentMap

namespace Q484.Crystal

variable {L : Type*} [Field L]

theorem trace_formal_lift (x : LaurentSeries L) (hx : 0 < x.order) :
    ∃ w : PowerSeries L, w ∈ IsLocalRing.maximalIdeal (PowerSeries L) ∧
      algebraMap (PowerSeries L) (LaurentSeries L) w = x := by
  refine ⟨PowerSeries.mk (fun n => x.coeff n), ?_, ?_⟩
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_mk, Nat.cast_zero, HahnSeries.coeff_eq_zero_of_lt_order hx]
    exact not_isUnit_zero
  · change ((PowerSeries.mk (fun n => x.coeff n) : PowerSeries L) : LaurentSeries L) = x
    ext i
    rw [PowerSeries.coeff_coe]
    split_ifs with hi
    · exact (HahnSeries.coeff_eq_zero_of_lt_order (hi.trans hx)).symm
    · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (le_of_not_gt hi)]

theorem trace_formal_ordinate_lift (v : LaurentSeries L) (ov : v.order = -3) :
    ∃ w : PowerSeries L, w ∈ IsLocalRing.maximalIdeal (PowerSeries L) ∧
      algebraMap (PowerSeries L) (LaurentSeries L) w = -1 / v := by
  have nv : v ≠ 0 := by
    intro h
    rw [h, HahnSeries.order_zero] at ov
    omega
  have nw : -1 / v ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) nv
  apply trace_formal_lift
  have h := HahnSeries.order_mul nw nv
  rw [div_mul_cancel₀ _ nv, HahnSeries.order_neg, HahnSeries.order_one, ov] at h
  omega

theorem trace_formal_map_mem (K : Subfield L) (w : PowerSeries K) :
    algebraMap (PowerSeries L) (LaurentSeries L) (PowerSeries.map K.subtype w) ∈
      (traceLaurentMap K).fieldRange := by
  refine ⟨(w : LaurentSeries K), ?_⟩
  change traceLaurentMap K (w : LaurentSeries K) =
    ((PowerSeries.map K.subtype w : PowerSeries L) : LaurentSeries L)
  ext i
  rw [traceLaurentMap_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs <;> simp

end Q484.Crystal
