import Q484.Scales.CoordinateOriginal

namespace Q484.Scales
open Filter Q484.Smooth
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem PaperScale.coordinate_actual_rank {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let N := (m i)^k
      let s := gridS k (m i)
      let x := gridY (m i)
      ∀ {H n : ℕ} {X F Y : Type} [Fintype X] [Fintype F] [DecidableEq F]
        [Fintype Y] [DecidableEq Y],
        (X ≃ Fin H × Y) → ((Fin n → Fin N) ↪ F) →
        ∀ {A : Matrix Y F ℂ} {B : Matrix F Y ℂ}, B*A = 1 →
        0 < H → 0 < n → Fintype.card X ≤ 2^(U/2) →
        let d := (Fintype.card X:ℝ)
        let ρ := d / smoothR (m i)^10
        let r := coordinateRank H n N s x ρ
        (∀ t : Fin (n*s) × Bool, H * ((8*(1/x)*N+4*(2:ℝ)^(waveBit t)) *
          (N:ℝ)^(n-1)) + (waveIndices x).card * ρ ≤ r) ∧
        r ≤ 2^U ∧ (r:ℝ) ≤ d / gridZ (m i) ∧ (r:ℝ) ≤ d/(2*(U:ℝ)^500) := by
  filter_upwards [h.grid_dyadic hk, h.grid_original k, h.grid_scales hk,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    h.m_top.eventually (eventually_gt_atTop 0)] with i hd hg hu hr hm
  intro U N s x H n X F Y _ _ _ _ _ e f A B hba hH hn hX d ρ r
  have hf : Fintype.card F ≤ Fintype.card Y := by
    have ha := (Matrix.rank_mul_le_left B A).trans B.rank_le_card_width
    simpa [hba] using ha
  have hne : N^n ≤ Fintype.card Y := by
    simpa [Fintype.card_fun] using (Fintype.card_le_of_embedding f).trans hf
  have hcard : H * (N:ℝ)^n ≤ d := by
    unfold d
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
    exact_mod_cast Nat.mul_le_mul_left H hne
  have hN : (N:ℝ) ≤ d := by
    have hnp : 0 < N := pow_pos hm _
    have hle : N ≤ N^n := by simpa only [pow_one] using Nat.pow_le_pow_right hnp hn
    exact (show (N:ℝ) ≤ (N:ℝ)^n by exact_mod_cast hle).trans
      ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ H from hH))).trans hcard)
  have hz : 1 ≤ gridZ (m i) := hu.2.2.2.2.1
  have hz' : 2*gridZ (m i) ≤ d := by
    have ht : 16*gridZ (m i)*(2:ℝ)^s ≤ (N:ℝ) := by simpa [N,s] using hd.1
    have hb := le_mul_of_one_le_right (show 0 ≤ 16*gridZ (m i) by linarith)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := s))
    linarith only [hb, hz, ht, hN]
  have hs : (2:ℝ)^s*smoothR (m i)^20 ≤ (N:ℝ) := by simpa [N,s] using hd.2
  have hp : 0 < U := lt_of_lt_of_le (by decide : 0 < 1024) hu.1
  obtain ⟨hc,he⟩ := coordinate_original (Nat.cast_pos.mpr hp) hn hcard hz' hr hg.1 hg.2 hs
  refine ⟨coordinateRank_le.mp le_rfl, ?_, hc, hc.trans he⟩
  have hd' : (r:ℝ) ≤ d := hc.trans (div_le_self (by unfold d; positivity) hz)
  exact (show r ≤ Fintype.card X from Nat.cast_le.mp hd').trans
    (hX.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ 2)))

end Q484.Scales
