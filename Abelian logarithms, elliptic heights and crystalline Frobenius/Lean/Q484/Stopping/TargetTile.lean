import Q484.Compression.Tile

namespace Q484.Stopping
open Q484.Compression

theorem target_tile_rows {d₀ m : ℕ} (Q : ℕ) (hd : d₀ ≤ m) :
    tileRows d₀ Q ≤ m := by
  by_cases hQ : Q = 0
  · simp [tileRows, hQ]
  by_contra! h
  exact (tileRows_minimal d₀ Q m h).not_ge
    (hd.trans (Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hQ)))

theorem target_sup_index_le {G : Type*} [AddCommGroup G] [Finite G]
    (S T : AddSubgroup G) {m : ℕ} (hs : S.index = m) :
    (S ⊔ T).index ≤ m := by
  rw [← hs]
  exact Nat.le_of_dvd AddSubgroup.index_pos (AddSubgroup.index_dvd_of_le le_sup_left)

end Q484.Stopping
