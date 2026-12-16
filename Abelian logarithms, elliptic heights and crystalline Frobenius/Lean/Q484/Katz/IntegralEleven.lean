import Q484.Katz.Eleven
import Q484.Katz.Short

namespace Q484.Katz
noncomputable section

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
variable (z : ℤ_[11])

def integralG₃ : ℤ_[11] := (7 + 11 * z) * (7 + 11 * z - 1728).inv
def integralG₂ : ℤ_[11] := 3 * integralG₃ z
def integralDisc : ℤ_[11] := integralG₂ z ^ 3 - 27 * integralG₃ z ^ 2

theorem elevenJ_mod : PadicInt.toZMod (7 + 11 * z) = 7 := by
  rw [map_add, map_mul, map_ofNat, map_ofNat,
      show (11 : ZMod 11) = 0 by decide, zero_mul, add_zero]

theorem elevenDen_mod : PadicInt.toZMod (7 + 11 * z - 1728) = 6 := by
  rw [map_sub, elevenJ_mod, map_ofNat]
  decide

theorem elevenDen_isUnit : IsUnit (7 + 11 * z - 1728) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod,
    RingHom.mem_ker, elevenDen_mod]
  decide

theorem integralG₃_mul : integralG₃ z * (7 + 11 * z - 1728) = 7 + 11 * z := by
  rw [integralG₃, mul_assoc, PadicInt.inv_mul (PadicInt.isUnit_iff.mp (elevenDen_isUnit z)),
    mul_one]

theorem integralG₃_mod : PadicInt.toZMod (integralG₃ z) = 3 := by
  have h := congrArg PadicInt.toZMod (integralG₃_mul z)
  rw [map_mul, elevenDen_mod, elevenJ_mod] at h
  apply mul_right_cancel₀ (by decide : (6 : ZMod 11) ≠ 0)
  rw [h]
  decide

theorem integralG₂_mod : PadicInt.toZMod (integralG₂ z) = 9 := by
  rw [integralG₂, map_mul, map_ofNat, integralG₃_mod]
  decide

theorem integralDisc_mod : PadicInt.toZMod (integralDisc z) = 2 := by
  rw [integralDisc, map_sub, map_pow, map_mul, map_pow, map_ofNat,
    integralG₂_mod, integralG₃_mod]
  decide

theorem integralG₂_isUnit : IsUnit (integralG₂ z) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod,
    RingHom.mem_ker, integralG₂_mod]
  decide

theorem integralG₃_isUnit : IsUnit (integralG₃ z) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod,
    RingHom.mem_ker, integralG₃_mod]
  decide

theorem integralDisc_isUnit : IsUnit (integralDisc z) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod,
    RingHom.mem_ker, integralDisc_mod]
  decide

theorem integralG₃_coe : (integralG₃ z : ℚ_[11]) = shortG₃ (7 + 11 * (z : ℚ_[11])) := by
  rw [shortG₃, eq_div_iff (sub_ne_zero.mpr (elevenAvoids z).2)]
  exact congrArg (fun x : ℤ_[11] => (x : ℚ_[11])) (integralG₃_mul z)

theorem integralG₂_coe : (integralG₂ z : ℚ_[11]) = shortG₂ (7 + 11 * (z : ℚ_[11])) := by
  rw [integralG₂, PadicInt.coe_mul, integralG₃_coe, shortG₃, shortG₂, ← mul_div_assoc]
  rfl

theorem integralDisc_coe : (integralDisc z : ℚ_[11]) = shortDisc (7 + 11 * (z : ℚ_[11])) := by
  rw [integralDisc, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_pow,
    integralG₂_coe, integralG₃_coe]
  rfl

end
end Q484.Katz
