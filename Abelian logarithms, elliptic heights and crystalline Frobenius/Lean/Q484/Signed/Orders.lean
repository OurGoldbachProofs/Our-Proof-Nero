import Mathlib

namespace Q484.Signed

open PowerSeries

variable {K : Type*} [Field K]

private theorem finite_signed_order {F : PowerSeries K} {r : ℕ}
    (oF : F.order = r) : F ≠ 0 := by
  intro h
  have hn := (PowerSeries.order_eq_nat.mp oF).1
  exact hn (by rw [h, map_zero])

/-- §8, lines 3550–3601. The two cleared equations are the reciprocity
identities. The arithmetic order inputs come from the leading vector. -/
theorem cleared_signed_orders {F G L M h d : PowerSeries K} {r : ℕ}
    (hh : h ≠ 0) (hd : d ≠ 0) (eF : F * h = L * d) (eG : G * h = M * d)
    (oF : F.order = r) (oG : G.order = r) :
    ∃ m : ℕ, L.order = m ∧ M.order = m ∧
      coeff m L / coeff m M = coeff r F / coeff r G := by
  have hL : L ≠ 0 := by
    intro hz
    exact mul_ne_zero (finite_signed_order oF) hh (by rw [eF, hz, zero_mul])
  have hM : M ≠ 0 := by
    intro hz
    exact mul_ne_zero (finite_signed_order oG) hh (by rw [eG, hz, zero_mul])
  have cross : L * G = F * M := by
    apply mul_right_cancel₀ hd
    calc
      L * G * d = L * d * G := mul_right_comm _ _ _
      _ = F * h * G := by rw [eF]
      _ = F * (G * h) := by rw [mul_assoc, mul_comm h G]
      _ = F * M * d := by rw [eG, mul_assoc]
  have oL := (PowerSeries.coe_toNat_order hL).symm
  have oM := (PowerSeries.coe_toNat_order hM).symm
  have eq := congrArg PowerSeries.order cross
  rw [PowerSeries.order_mul, PowerSeries.order_mul, oG, oF, oL, oM] at eq
  have natEq : L.order.toNat + r = r + M.order.toNat := by exact_mod_cast eq
  rw [Nat.add_comm r M.order.toNat] at natEq
  have same := Nat.add_right_cancel natEq
  refine ⟨L.order.toNat, oL, ?_, ?_⟩
  · rw [same]
    exact oM
  · have hm : coeff L.order.toNat M ≠ 0 := by
      rw [same]
      exact PowerSeries.coeff_order hM
    rw [div_eq_div_iff hm (PowerSeries.order_eq_nat.mp oG).1]
    have lead := congrArg (fun f : PowerSeries K => constantCoeff (divXPowOrder f)) cross
    simp only [divXPowOrder_mul, map_mul, constantCoeff_divXPowOrder,
      oG, oF, ENat.toNat_coe, same] at lead
    rw [same]
    exact lead

/-- §8, lines 3624–3630. Apply to the divisibility from Sprung 7.16
after extending coefficients to the field, with c equal to p^n. -/
theorem signed_order_lower_bound {ξ L : PowerSeries K} {c : K} {r m : ℕ}
    (hc : c ≠ 0) (hdiv : ξ ∣ C c * L) (oξ : ξ.order = r) (oL : L.order = m) :
    r ≤ m := by
  have oc : (C c).order = 0 := by
    by_contra h
    exact hc (by simpa using PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp h)
  obtain ⟨t, ht⟩ := hdiv
  have hle : ξ.order ≤ (C c * L).order := by
    rw [ht, PowerSeries.order_mul]
    simpa only [add_zero] using add_le_add (le_refl ξ.order) (show 0 ≤ t.order from bot_le)
  rw [PowerSeries.order_mul, oc, zero_add, oξ, oL] at hle
  exact_mod_cast hle

end Q484.Signed
