import Mathlib

namespace Q484.Crystal
variable {R S : Type*} [CommRing R] [CommRing S]

open PowerSeries in
theorem trace_dual_formal (f : PowerSeries R) (h₀ : constantCoeff f = 0)
    (h₁ : IsUnit (coeff 1 f)) (ev : PowerSeries R →+* S)
    (he : ev f = 0) : ev X = 0 := by
  obtain ⟨g,rfl⟩ := X_dvd_iff.mpr h₀
  rw [mul_comm, coeff_succ_mul_X 0, coeff_zero_eq_constantCoeff_apply] at h₁
  rw [map_mul] at he
  exact ((isUnit_iff_constantCoeff.mpr h₁).map ev).mul_right_cancel
    (he.trans (zero_mul _).symm)

open Polynomial in
theorem trace_dual_polynomial [IsLocalRing R] (f : R[X]) (h₀ : f.coeff 0 = 0)
    (h₁ : IsUnit (f.coeff 1)) (x : R) (hx : x ∈ IsLocalRing.maximalIdeal R)
    (he : f.eval x = 0) : x = 0 := by
  obtain ⟨g,rfl⟩ := X_dvd_iff.mpr h₀
  rw [mul_comm, coeff_mul_X g 0, coeff_zero_eq_eval_zero] at h₁
  have hd := sub_dvd_eval_sub 0 x g
  rw [zero_sub, neg_dvd] at hd
  have hm := (IsLocalRing.maximalIdeal R).mem_of_dvd hd hx
  have hu : IsUnit (g.eval x) := by
    have hs : IsUnit (g.eval 0 - g.eval x + g.eval x) := by simpa using h₁
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hs).resolve_left
      ((IsLocalRing.mem_maximalIdeal _).mp hm)
  rw [eval_mul,eval_X] at he
  exact hu.mul_right_cancel (he.trans (zero_mul _).symm)

theorem trace_dual_nilpotent [IsLocalRing R] (f : PowerSeries R)
    (h₀ : PowerSeries.constantCoeff f = 0) (h₁ : IsUnit (PowerSeries.coeff 1 f))
    (x : R) (n : ℕ) (hx : x^n = 0) (he : (PowerSeries.trunc n f).eval x = 0) : x = 0 := by
  by_cases hn : 1 < n
  · apply trace_dual_polynomial _ _ _ x _ he
    · simp [PowerSeries.coeff_trunc, show 0 < n by omega, h₀]
    · simpa [PowerSeries.coeff_trunc, hn] using h₁
    · apply (IsLocalRing.mem_maximalIdeal _).mpr
      intro hu
      have hz := hu.pow n
      rw [hx] at hz
      exact not_isUnit_zero hz
  have hle : n ≤ 1 := le_of_not_gt hn
  interval_cases n
  · simp at hx
  · simpa using hx

end Q484.Crystal
