import Q484.Stopping.IndexCard

namespace Q484.Tensor
open scoped Classical

theorem sampledStationCard {η α I : Type*} [Fintype η] [Fintype I]
    {m₂ N b k H : ℕ} (S : AddSubgroup (η → ZMod N)) [Fintype S]
    (full : Finset α) (hi : S.index = m₂) (hb : Fintype.card η = b)
    (hN : N = m₂ ^ k) (e : I ≃ Fin H × (↥full → Fin m₂ × Multiplicative S))
    (hH : 0 < H) (hm : 0 < m₂) :
    m₂ * Fintype.card (Multiplicative S) = N ^ b ∧ 0 < Fintype.card I ∧
      Fintype.card I = H * N ^ (b * full.card) := by
  have hn : 0 < N := hN.symm ▸ pow_pos hm k
  letI : NeZero N := ⟨hn.ne'⟩
  have hc := Q484.Stopping.index_card_multiplicative S m₂ hi
  rw [Fintype.card_congr (Multiplicative.toAdd :
    Multiplicative (η → ZMod N) ≃ (η → ZMod N)), Fintype.card_fun, ZMod.card, hb] at hc
  have he : Fintype.card I = H * N ^ (b * full.card) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, ← hc, pow_mul]
  exact ⟨hc.symm, he.symm ▸ Nat.mul_pos hH (pow_pos hn _), he⟩

end Q484.Tensor
