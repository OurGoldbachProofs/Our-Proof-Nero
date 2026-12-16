import Q473Plus.Surface.Five

namespace Q473Plus.Surface

theorem correction_period_iff {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (L s : ℕ) :
    (∃ b, ∀ h ≥ b, correction p L (h+s) = correction p L h) ↔
      orderOf (2 : ZMod (p ^ (L - 1))) ∣ s := by
  have prime : p.Prime := Fact.out
  have odd := prime.odd_of_ne_two (by omega)
  have cop : Nat.Coprime 2 (p^(L-1)) := odd.coprime_two_left.pow_right _
  haveI : NeZero (p^(L-1)) := ⟨pow_ne_zero _ prime.ne_zero⟩
  have ho : 0 < orderOf (2 : ZMod (p ^ (L - 1))) := by
    have t := orderOf_pos (ZMod.unitOfCoprime 2 cop)
    rw [← orderOf_units,ZMod.coe_unitOfCoprime,Nat.cast_ofNat] at t
    exact t
  exact ⟨correction_least prime.ne_one ho,
    fun hs => ⟨1,fun _ hh => correction_period prime.ne_one hh L hs⟩⟩

theorem correction_five_period_iff (L s : ℕ) (hL : 2 ≤ L) :
    (∃ b, ∀ h ≥ b, correction 5 L (h+s) = correction 5 L h) ↔
      4 * 5 ^ (L-2) ∣ s := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [correction_period_iff (by decide : 5 ≤ 5), show L-1 = L-2+1 by omega, order_five_power]

end Q473Plus.Surface
