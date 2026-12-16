import Q484.Quant.DiscCardBudget
import Q484.Quant.StationDegreeScale

namespace Q484.Quant
open Q484.Criterion Q484.Tensor Q484.Scales Filter NumberField Real
open scoped Classical

set_option maxHeartbeats 2400000 in
theorem word_tail {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (E : ℕ) (V : Type) [Fintype V] [DecidableEq V] :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let t := U^100
      let digits := (m i)^15
      let entryBound := (2:ℝ)^((m i)^12)
      ∀ {F L I J : Type} [Field F] [NumberField F] [Field L] [NumberField L]
        [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ] [Fintype I] [Fintype J]
        (s : Finset (Ideal (RingOfIntegers F))) (steps deg width : ℕ),
        s.card ≤ Module.finrank ℚ F → Module.finrank ℚ F ≤ m i^E →
        steps ≤ U → deg ≤ m i^2 → width ≤ 2^U →
        Fintype.card I + Fintype.card J ≤ 2^(2*U) →
        let gridSize := t*((0+1)*deg)+1
        let Terms := ↥s × (V → Fin gridSize) × (F →ₐ[L] ℂ)
        let degree := 1 + t*(2+2*steps)
        let rows := Real.sqrt (Fintype.card (StationStreams steps width t))
        let pathCount := (Fintype.card Terms : ℝ) * (Fintype.card (StationPath steps I (I ⊕ J)) : ℝ)^t
        let mass := pathCount * (2 * (2 * (digits : ℝ) + 1))^degree
        let loss := rows * (2 * (pathCount * ((degree : ℝ) * (2 / (2 : ℝ)^digits) * entryBound^degree)))
        gridSize ≤ m i^4 ∧ m i ≤ digits * degree ∧
        (U : ℝ) ≤ (U : ℝ)^2 ∧ digits * degree ≤ 2^U ∧ Fintype.card Terms ≤ 2^U ∧
        loss + rows * (2 * mass / (2 : ℝ)^(m i)) ≤ (2:ℝ)^(-((U:ℝ)^380)) := by
  filter_upwards [disc_actual_card h hk 4 E 15 V, disc_tail_polynomial h hk 110 12 380,
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 8),
    h.m_top.eventually (eventually_ge_atTop 2), aux_degree_eventually h k,
    h.m_top.eventually (grid_size hk 16)] with i hc ht hu hm ha hg
  intro U t digits entryBound F L I J _ _ _ _ _ _ _ _ _ s steps deg width hs hf hb hd hw hi
    gridSize Terms degree rows pathCount mass loss
  have hu' : 8 ≤ U := hu
  have hn : gridSize ≤ m i^4 := by
    apply grid_degree_succ (e := 1+2) hm
    rw [pow_add, pow_one, zero_add, one_mul]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by omega : 0 < U) (by decide : 100 ≤ 110)).trans ha) hd
  obtain ⟨hterms,hdeg,_⟩ := hc (G := L) s steps t 0 deg digits hs hf hb le_rfl hn le_rfl
  obtain ⟨hrows, hpaths, hdeg'⟩ := disc_card_tail hu' hb (show t ≤ U^100 from le_rfl) hw hi hterms
  have hu1 : 1 ≤ (U:ℝ) := by exact_mod_cast (show 1 ≤ U by omega)
  have hprec : m i ≤ digits := Nat.le_self_pow (by decide : 15 ≠ 0) _
  refine ⟨hn, hprec.trans (Nat.le_mul_of_pos_right _ (by unfold degree; omega)),
    le_self_pow₀ hu1 (by decide), ?_, hterms, ?_⟩
  · exact (Nat.mul_le_mul_left digits hdeg).trans ((le_of_eq (pow_succ (m i) 15).symm).trans hg)
  exact ht rows pathCount entryBound degree (Real.sqrt_nonneg _) hrows
    (by unfold pathCount; positivity) hpaths (by unfold entryBound; positivity) le_rfl hdeg'

end Q484.Quant
