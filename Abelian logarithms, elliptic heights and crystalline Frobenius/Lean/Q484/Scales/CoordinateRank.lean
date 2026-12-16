import Q484.Scales.TensorRank

namespace Q484.Scales
open Q484.Smooth

noncomputable def coordinateRank (H m N s : ℕ) (x ρ : ℝ) : ℕ :=
  Finset.univ.sup fun t : Fin (m*s) × Bool =>
    ⌈H * ((8 * (1/x) * N + 4 * (2:ℝ)^(waveBit t)) * (N:ℝ)^(m-1)) +
      (waveIndices x).card * ρ⌉₊

theorem coordinateRank_le {H m N s r : ℕ} {x ρ : ℝ} :
    coordinateRank H m N s x ρ ≤ r ↔
      ∀ t : Fin (m*s) × Bool,
        H * ((8 * (1/x) * N + 4 * (2:ℝ)^(waveBit t)) * (N:ℝ)^(m-1)) +
          (waveIndices x).card * ρ ≤ r := by
  simp only [coordinateRank, Finset.sup_le_iff, Finset.mem_univ, forall_true_left,
    Nat.ceil_le]

theorem coordinate_rank {H m N s U : ℕ} {X F Y : Type*}
    [Fintype X] [Fintype F] [DecidableEq F] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    {A : Matrix Y F ℂ} {D : Matrix F Y ℂ} (hda : D * A = 1)
    {x ρ : ℝ} (hd : Fintype.card X ≤ 2^(U/2)) (hu : 1024 ≤ U)
    (hx : 1 ≤ x) (hr : ρ ≤ (2:ℝ)^(U/2))
    (hw : (waveIndices x).card ≤ 2^(U/4))
    (hb : ∀ t : Fin (m*s) × Bool, (2:ℝ)^(waveBit t) ≤ N) :
    (∀ t : Fin (m*s) × Bool,
      H * ((8 * (1/x) * N + 4 * (2:ℝ)^(waveBit t)) * (N:ℝ)^(m-1)) +
        (waveIndices x).card * ρ ≤ (coordinateRank H m N s x ρ : ℝ)) ∧
      coordinateRank H m N s x ρ ≤ 2^U := by
  refine ⟨coordinateRank_le.mp le_rfl, coordinateRank_le.mpr ?_⟩
  intro t
  have hm : 0 < m := Nat.pos_of_ne_zero (by
    intro h
    have ht := t.1.isLt
    simp [h] at ht)
  have hf : Fintype.card F ≤ Fintype.card Y := by
    have ha := (Matrix.rank_mul_le_left D A).trans D.rank_le_card_width
    simpa [hda] using ha
  have hn : N^m ≤ Fintype.card Y := by
    simpa [Fintype.card_fun] using (Fintype.card_le_of_embedding f).trans hf
  have hh : H * (N:ℝ)^m ≤ (2:ℝ)^(U/2) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin] at hd
    exact_mod_cast (Nat.mul_le_mul_left H hn).trans hd
  have hg : 8 * (1/x) * N + 4 * (2:ℝ)^(waveBit t) ≤ 12 * (N:ℝ) := by
    have h1 : 1/x ≤ 1 := div_le_self (by norm_num) hx
    linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) N), hb t]
  have hw' : ((waveIndices x).card:ℝ) ≤ (2:ℝ)^(U/4) := by exact_mod_cast hw
  have hp : (12:ℝ) ≤ 2^(U/4) := by
    exact (show (12:ℝ) ≤ 2^4 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast
  calc
    _ ≤ H * ((12 * (N:ℝ)) * (N:ℝ)^(m-1)) +
        (2:ℝ)^(U/4) * 2^(U/2) := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hg (by positivity)) (by positivity))
        ((mul_le_mul_of_nonneg_left hr (by positivity)).trans
          (mul_le_mul_of_nonneg_right hw' (by positivity)))
    _ = 12 * (H * (N:ℝ)^m) + (2:ℝ)^(U/4) * 2^(U/2) := by
      rw [mul_assoc (12:ℝ), ← pow_succ', Nat.sub_add_cancel hm]
      ring
    _ ≤ 2^(U/4) * (2:ℝ)^(U/2) + (2:ℝ)^(U/4) * 2^(U/2) :=
      add_le_add (mul_le_mul hp hh (by positivity) (by positivity)) le_rfl
    _ = (2:ℝ)^(U/4+U/2+1) := by rw [pow_succ, pow_add]; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

theorem coordinateRank_small {H m N s : ℕ} {x ρ z D : ℝ}
    (hm : 0 < m) (hz : 0 < z) (hx : 1 ≤ x^3) (hxz : 32*z ≤ x)
    (hn : 16*z*2^s ≤ N) (hd : H * (N:ℝ)^m ≤ D)
    (hr : 0 ≤ ρ) (he : 4*x^3*z*ρ ≤ D) :
    coordinateRank H m N s x ρ ≤ ⌈D/z⌉₊ :=
  coordinateRank_le.mpr (whole_grid_rank hm hz hx hxz hn hd hr he)

end Q484.Scales
