import Q484.Mixed.ExpRadius

namespace Q484.Mixed

open NormedSpace
open scoped NNReal ENNReal

variable {F : Type*} [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F]
  {p N : ℕ}

theorem norm_natCast_of_not_dvd (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1)
    (hN : ¬ p ∣ N) : ‖(N : F)‖ = 1 :=
  coprime_natCast_norm hsmall (hp.coprime_iff_not_dvd.mpr hN)

/-- Division by a prime-to-p grid denominator is an isometry at zero. -/
theorem enorm_div_natCast (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1)
    (hN : ¬ p ∣ N) (x : F) : ‖x / (N : F)‖ₑ = ‖x‖ₑ := by
  have h : ‖x / (N : F)‖₊ = ‖x‖₊ := by
    apply NNReal.eq
    change ‖x / (N : F)‖ = ‖x‖
    rw [norm_div, norm_natCast_of_not_dvd hp hsmall hN, div_one]
  exact congrArg (fun a : ℝ≥0 => (a : ℝ≥0∞)) h

theorem div_mem_exp_disk (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1)
    (hN : ¬ p ∣ N) {x : F} (hx : ‖x‖ₑ < (expSeries F F).radius) :
    ‖x / (N : F)‖ₑ < (expSeries F F).radius := by
  rw [enorm_div_natCast hp hsmall hN]
  exact hx

/-- The entire open disk of convergence is an additive group. -/
noncomputable def expDisk (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1) : AddSubgroup F where
  carrier := {x : F | ‖x‖ₑ < (expSeries F F).radius}
  zero_mem' := by simpa only [Set.mem_setOf_eq, enorm_zero] using
    expSeries_radius_pos_prime hp hsmall
  add_mem' := by
    intro x y hx hy
    have h := IsUltrametricDist.norm_add_le_max x y
    rcases le_max_iff.mp h with h | h
    · exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (show ‖x + y‖₊ ≤ ‖x‖₊ from h)) hx
    · exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (show ‖x + y‖₊ ≤ ‖y‖₊ from h)) hy
  neg_mem' := by
    intro x hx
    simpa only [Set.mem_setOf_eq, enorm_neg] using hx

@[simp] theorem mem_expDisk (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1) {x : F} :
    x ∈ expDisk hp hsmall ↔ ‖x‖ₑ < (expSeries F F).radius := Iff.rfl

theorem expDisk_bound (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1)
    (x : expDisk hp hsmall) : ‖(x : F)‖ₑ < (expSeries F F).radius := x.property

/-- The normalized logarithm of the marked division point lies in the same disk. -/
noncomputable def expDiskDiv (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1)
    (hN : ¬ p ∣ N) (x : expDisk hp hsmall) : expDisk hp hsmall :=
  ⟨(x : F) / (N : F), div_mem_exp_disk hp hsmall hN (expDisk_bound hp hsmall x)⟩

theorem expDiskDiv_nsmul (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1)
    (hN : ¬ p ∣ N) (x : expDisk hp hsmall) : N • expDiskDiv hp hsmall hN x = x := by
  have h0 : N ≠ 0 := fun h => hN (h ▸ dvd_zero p)
  apply Subtype.ext
  change N • ((x : F) / (N : F)) = (x : F)
  rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h0)]

end Q484.Mixed
