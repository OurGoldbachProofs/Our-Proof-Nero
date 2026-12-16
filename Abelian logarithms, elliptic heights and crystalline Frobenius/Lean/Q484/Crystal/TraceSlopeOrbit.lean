import Mathlib

namespace Q484.Crystal
variable {G : Type*} [AddGroup G] {N ℓ : ℕ} {T R : G}

theorem trace_slope_periodic (hT : N • T = 0) (R : G) :
    Function.Periodic (fun i : ℕ => R + i • T) N := by
  intro i
  change R + (i + N) • T = R + i • T
  rw [add_nsmul,hT,add_zero]

theorem trace_slope_orbit_outside (hT : N • T = 0)
    (hR : R ∉ AddSubgroup.zmultiples T) (i : ℕ) :
    R + i • T ≠ 0 ∧ R + i • T ≠ T ∧ R + i • T ≠ -T ∧
      R + (i + N) • T = R + i • T := by
  have ht : T ∈ AddSubgroup.zmultiples T :=
    AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_zsmul T⟩
  have avoid : R + i • T ∉ AddSubgroup.zmultiples T := by
    intro h
    have e := (AddSubgroup.zmultiples T).sub_mem h (nsmul_mem ht i)
    rw [add_sub_cancel_right] at e
    exact hR e
  exact ⟨fun e => avoid (by rw [e]; exact (AddSubgroup.zmultiples T).zero_mem),
    fun e => avoid (by rw [e]; exact ht),
    fun e => avoid (by rw [e]; exact (AddSubgroup.zmultiples T).neg_mem ht),
    trace_slope_periodic hT R i⟩

theorem trace_slope_coprime_outside (hT : N • T = 0) (hR : ℓ • R = 0)
    (hne : R ≠ 0) (hcop : Nat.Coprime N ℓ) : R ∉ AddSubgroup.zmultiples T := by
  intro h
  obtain ⟨a,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have hn : N • (a • T) = 0 := by
    rw [← natCast_zsmul,zsmul_comm,natCast_zsmul,hT,smul_zero]
  have hd : addOrderOf (a • T) ∣ 1 :=
    (Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hR)).trans (dvd_of_eq hcop.gcd_eq_one)
  have he := addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
  rw [one_smul] at he
  exact hne he

theorem trace_slope_orbit (hT : N • T = 0) (hR : ℓ • R = 0) (hne : R ≠ 0)
    (hcop : Nat.Coprime N ℓ) (i : ℕ) :
    R + i • T ≠ 0 ∧ R + i • T ≠ T ∧ R + i • T ≠ -T ∧
      R + (i + N) • T = R + i • T :=
  trace_slope_orbit_outside hT (trace_slope_coprime_outside hT hR hne hcop) i

end Q484.Crystal
