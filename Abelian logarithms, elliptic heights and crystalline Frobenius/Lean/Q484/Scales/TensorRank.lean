import Q484.Scales.TensorBudget

namespace Q484.Scales
open Q484.Smooth Q484.Compression

theorem grid_rank_cap {U : ℕ} {D z : ℝ} (hz : 1 ≤ z) (hd : D ≤ 2^(U/2)) :
    ⌈D/z⌉₊ ≤ 2^U := by
  apply Nat.ceil_le.mpr
  push_cast
  exact (div_le_iff₀ (by linarith : 0 < z)).mpr
    (hd.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.div_le_self U 2)).trans
      (le_mul_of_one_le_right (by positivity) hz)))

theorem grid_rank {m s H N : ℕ} {D z y ρ L : ℝ}
    (hz : 0 < z) (hy : 1 ≤ y^3) (hyz : 32*z ≤ y)
    (hn : 16*z*2^s ≤ N) (hl : 0 ≤ L) (hd : H * (N * L) ≤ D)
    (hr : 0 ≤ ρ) (he : 4*y^3*z*ρ ≤ D) (t : Fin (m*s) × Bool) :
    H * ((8 * (1/y) * N + 4 * (2 : ℝ)^(waveBit t)) * L) +
      (waveIndices y).card * ρ ≤ (⌈D/z⌉₊ : ℝ) := by
  have hp : 0 < y := by linarith
  have hb : waveBit t < s := ((finProdFinEquiv (m := m) (n := s)).symm t.1).2.isLt
  have hb' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb.le
  have h1 : 8 * (1/y) * (N:ℝ) * z ≤ N / 4 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hyz (Nat.cast_nonneg (α := ℝ) N)]
  have h2 : 4 * (2:ℝ)^(waveBit t) * z ≤ N / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hb' hz.le]
  have h3 : (8 * (1/y) * (N:ℝ) + 4 * (2:ℝ)^(waveBit t)) * z ≤ N / 2 := by
    rw [add_mul]; linarith
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hl)
    (Nat.cast_nonneg (α := ℝ) H)
  have h5 := mul_le_mul_of_nonneg_right (grid_wave_card hy) (mul_nonneg hr hz.le)
  apply le_trans _ (Nat.le_ceil (D/z))
  apply (le_div_iff₀ hz).mpr
  linarith only [h4, h5, hd, he]

theorem whole_grid_rank {m s H N : ℕ} {D z y ρ : ℝ}
    (hm : 0 < m) (hz : 0 < z) (hy : 1 ≤ y^3) (hyz : 32*z ≤ y)
    (hn : 16*z*2^s ≤ N) (hd : H * (N:ℝ)^m ≤ D)
    (hr : 0 ≤ ρ) (he : 4*y^3*z*ρ ≤ D) (t : Fin (m*s) × Bool) :
    H * ((8 * (1/y) * N + 4 * (2 : ℝ)^(waveBit t)) * (N:ℝ)^(m-1)) +
      (waveIndices y).card * ρ ≤ (⌈D/z⌉₊ : ℝ) := by
  exact grid_rank hz hy hyz hn (by positivity)
    (by rw [← pow_succ', Nat.sub_add_cancel hm]; exact hd) hr he t

end Q484.Scales
