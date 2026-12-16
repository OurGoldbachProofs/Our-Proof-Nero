import Q484.MovingCompare.WordRankScale

namespace Q484.MovingCompare
open Filter Q484.Smooth Q484.Scales
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem eventual_rank_family {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (C c : ℝ) :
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
        r ≤ 2^U ∧ r ≤ Fintype.card X/(2*U^500) ∧
        ∀ q : ℕ, (q:ℝ) * smoothR (m i)^30 ≤ d * C * (U:ℝ)^c →
          (waveIndices x).card * q ≤ Fintype.card X / (4*U^500) := by
  filter_upwards [h.coordinate_actual_rank hk, eventual_word_rank h hk C c,
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 1)] with i hc hw hu
  intro U N s x H n X F Y _ _ _ _ _ e f A B hba hH hn hX d ρ r
  obtain ⟨hshift,hr,_,hr'⟩ := hc e f hba hH hn hX
  exact ⟨hshift,hr,rank_to_nat (u := U) hu hr',hw (Fintype.card X)⟩

end Q484.MovingCompare
