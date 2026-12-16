import Q484.Scales.TensorRank

namespace Q484.Scales
open Q484.Smooth Q484.Compression

theorem grid_dimensions {H n m s U h D : ℕ} (hu : 2 ≤ U)
    (hh : H ≤ 2^h) (hi : D ≤ H * (2^n)^m) (hl : 2^(m*s) ≤ D)
    (hc : 2*(h+n*m) ≤ U) :
    D ≤ 2^(U/2) ∧ m*s+1 ≤ U := by
  have hd : D ≤ 2^(U/2) := by
    calc
      _ ≤ 2^h * (2^n)^m := hi.trans (Nat.mul_le_mul_right _ hh)
      _ = 2^(h+n*m) := by rw [pow_add, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hl.trans hd)
  exact ⟨hd, by omega⟩

theorem product_grid_rank {m s H N : ℕ} {I : Type*} [Fintype I]
    {Y : Fin m → Type*} [∀ j, Fintype (Y j)]
    (e : I ≃ Fin H × (∀ j, Y j)) (hnY : ∀ j, N ≤ Fintype.card (Y j))
    {z y ρ : ℝ} (hz : 0 < z) (hy : 1 ≤ y^3) (hyz : 32*z ≤ y)
    (hn : 16*z*2^s ≤ N) (hr : 0 ≤ ρ) (he : 4*y^3*z*ρ ≤ Fintype.card I)
    (t : Fin (m*s) × Bool) :
    H * ((8 * (1/y) * N + 4 * (2 : ℝ)^(waveBit t)) *
      ∏ k ∈ Finset.univ.erase (gridActive t), (Fintype.card (Y k) : ℝ)) +
      (waveIndices y).card * ρ ≤ (⌈(Fintype.card I : ℝ)/z⌉₊ : ℝ) := by
  refine grid_rank hz hy hyz hn (by positivity) ?_ hr he t
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
  push_cast
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (gridActive t))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hnY (gridActive t))) (by positivity)) (by positivity)

end Q484.Scales
