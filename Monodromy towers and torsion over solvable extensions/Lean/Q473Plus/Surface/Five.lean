import Q473Plus.Surface.Correction

namespace Q473Plus.Surface

theorem order_five : orderOf (2 : ZMod 5) = 4 := by
  rw [orderOf_eq_iff (by decide : 0 < 4)]
  refine ⟨by decide,?_⟩
  intro m hm hp
  interval_cases m <;> decide

theorem five_multiple (k j : ℕ) :
    1 ≡ 2 ^ (4*j) [MOD 5 ^ (k+1)] ↔ 5 ^ k ∣ j := by
  by_cases hz : j = 0
  · simp [hz,Nat.ModEq]
  have h : multiplicity 5 (16 - 1 : ℕ) = 1 := by
    apply multiplicity_eq_of_dvd_of_not_dvd <;> decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have lte := Nat.multiplicity_pow_sub_pow (p := 5) (by decide : Odd 5)
    (by decide : (1 : ℕ) < 16) (by decide) (by decide) hz
  rw [one_pow,h] at lte
  rw [← level_hit (by decide : (5 : ℕ) ≠ 1) (by positivity : 0 < 4*j),
    pow_mul,show (2 : ℕ)^4 = 16 by decide,lte,
    Nat.pow_dvd_iff_le_multiplicity (by decide : (5 : ℕ) ≠ 1) hz]
  omega

theorem order_five_power (k : ℕ) :
    orderOf (2 : ZMod (5 ^ (k+1))) = 4 * 5 ^ k := by
  apply Nat.dvd_antisymm
  · exact (level_order _ _).mp ((five_multiple k (5 ^ k)).mpr (dvd_refl _))
  · have all (n : ℕ) (h : 1 ≡ 2 ^ n [MOD 5 ^ (k+1)]) : 4 * 5 ^ k ∣ n := by
      have h₄ := (level_order 5 n).mp (h.of_dvd (dvd_pow_self 5 (Nat.succ_ne_zero k)))
      rw [order_five] at h₄
      obtain ⟨j,rfl⟩ := h₄
      exact Nat.mul_dvd_mul_left 4 ((five_multiple k j).mp h)
    exact all _ ((level_order _ _).mpr (dvd_refl _))

end Q473Plus.Surface
