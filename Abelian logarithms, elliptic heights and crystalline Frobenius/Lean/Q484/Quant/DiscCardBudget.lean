import Q484.Quant.DiscCardActual
import Q484.Quant.DiscTail

namespace Q484.Quant
open Q484.Criterion Q484.Tensor Q484.Scales Filter NumberField Real
open scoped Classical

set_option maxRecDepth 4096
set_option maxHeartbeats 2200000

/-- The polynomial radix covers the truncation precision and both
rounding errors for the same paired network and the same grid. -/
theorem disc_card_budget {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (d e g w : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let r := (m i)^(g+3)
      ∀ {F G I J : Type} [Field F] [NumberField F] [Field G] [NumberField G]
        [Algebra G F] [FiniteDimensional G F] [Algebra G ℂ] [Fintype I] [Fintype J]
        (places : Finset (Ideal (RingOfIntegers F))) (b t depth deg width : ℕ)
        (entry diam : ℝ),
        places.card ≤ Module.finrank ℚ F → Module.finrank ℚ F ≤ m i^e →
        b ≤ U → t ≤ U^100 → t*((depth+1)*deg)+1 ≤ m i^d →
        width ≤ 2^U → Fintype.card I + Fintype.card J ≤ 2^(2*U) →
        0 ≤ entry → entry ≤ (2:ℝ)^((m i)^g) → 0 ≤ diam → diam ≤ U →
        let T := ↥places × (ι → Fin (t*((depth+1)*deg)+1)) × (F →ₐ[G] ℂ)
        let degree := 1 + t*(2+2*b)
        let rows := Real.sqrt (Fintype.card (StationStreams b width t))
        let count := (Fintype.card T : ℝ) * (Fintype.card (StationPath b I (I ⊕ J)) : ℝ)^t
        Nonempty T →
        m i ≤ r*degree ∧
        diam * (log (Fintype.card (PairedIndex r degree T)) / log 2) ≤ (U:ℝ)^2 ∧
        rows * (2 * (count * ((degree:ℝ) * (2 / (2:ℝ)^r) * entry^degree))) +
        rows * (2 * (count * (2 * (2 * (r:ℝ) + 1))^degree) / (2:ℝ)^(m i)) ≤
          (2:ℝ)^(-((U:ℝ)^w)) := by
  filter_upwards [disc_actual_card h hk d e (g+3) ι, disc_tail_polynomial h hk 110 g w,
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 8)] with i cards tail hu
  intro U r F G I J _ _ _ _ _ _ _ _ _ places b t depth deg width entry diam
    hp hf hb ht hn hw hi he he' hdiam hdu T degree rows count hne
  let _ : Nonempty T := hne
  obtain ⟨hc, _, hpair⟩ := cards (G := G) places b t depth deg r hp hf hb ht hn le_rfl
  obtain ⟨hrows, hcount, hdeg⟩ := disc_card_tail hu hb ht hw hi hc
  have hm : m i ≤ r := Nat.le_self_pow (by omega : g+3 ≠ 0) _
  refine ⟨hm.trans (Nat.le_mul_of_pos_right _ (by unfold degree; omega)),
    paired_overhead (T := T) hpair hdiam hdu, ?_⟩
  exact tail rows count entry degree (Real.sqrt_nonneg _) hrows
    (by unfold count; positivity) hcount he he' hdeg

end Q484.Quant
