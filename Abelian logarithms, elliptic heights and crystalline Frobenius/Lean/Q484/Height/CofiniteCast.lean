import Mathlib

namespace Q484.Height

theorem cofinite_cast (n : ℤ) (hn : n ≠ 0) :
    ∀ᶠ l : Nat.Primes in Filter.cofinite, (n : ZMod l.val) ≠ 0 := by
  have hfin : ((fun l : Nat.Primes => l.val) ⁻¹' Set.Iic n.natAbs).Finite :=
    (Set.finite_Iic n.natAbs).preimage Subtype.val_injective.injOn
  filter_upwards [hfin.eventually_cofinite_notMem] with l hl
  intro hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd n l.val).mp hz
  have hdiv : l.val ∣ n.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact hl (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdiv)

end Q484.Height
