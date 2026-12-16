import Q484.Quant.WordTail
import Q484.Quant.PaperTrace

namespace Q484.TraceFull
open Q484.Quant Q484.Criterion Q484.Tensor Q484.Scales Filter

/- Section 3.5, lines 4780–4802. The station, path and sample counts
may use a quadratic exponent in U, absorbing any fixed multiple of U.
The signed expansion has exactly 2^U fractional bits. -/
set_option maxHeartbeats 2400000 in
theorem asymRound {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k) (C : ℕ) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let r : ℕ := 2^U
      let B := (2:ℝ)^((m i)^C)
      ∀ {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
        (steps width t : ℕ) (a₀ : ℝ),
        steps ≤ U^2 → width ≤ 2^(U^2) → t ≤ U^100 →
        Fintype.card I + Fintype.card J ≤ 2^(2*U^2) →
        Fintype.card T ≤ 2^(U^2) →
        a₀ ≤ (2:ℝ)^(-((U:ℝ)^380)) →
        let degree := 1 + t * (2 + 2*steps)
        let mass := (Fintype.card T : ℝ) * (Fintype.card (StationPath steps I (I ⊕ J)) : ℝ)^t
        let coeffMass := mass * (2 * (2 * (r : ℝ) + 1))^degree
        let loss := Real.sqrt (Fintype.card (StationStreams steps width t)) *
          (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^r) * B^degree)))
        m i ≤ r * degree ∧
        a₀ + (2 : ℝ) ^ (-((U:ℝ) ^ 390)) + (loss +
          Real.sqrt (Fintype.card (StationStreams steps width t)) *
            (2 * coeffMass / (2 : ℝ)^(m i))) ≤ (2:ℝ)^(-((U:ℝ)^350)) := by
  filter_upwards [disc_tail h hk 220 C 380,
    h.m_top.eventually (grid_size hk (C+3)),
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 8)] with i htail hg hu
  intro U r B I J T _ _ _ steps width t a₀ hs hw ht hIJ hT ha degree mass coeffMass loss
  have hu' : 8 ≤ U := hu
  have huR : 8 ≤ (U:ℝ) := by exact_mod_cast hu'
  have hpow : U ≤ U^2 := Nat.le_self_pow (by decide) _
  have hr : (m i)^(C+3) ≤ r := hg
  have hp : m i ≤ r := (Nat.le_self_pow (by omega : C+3 ≠ 0) _).trans hr
  have hcard := disc_card_tail (hu'.trans hpow) hs
    (ht.trans (Nat.pow_le_pow_left hpow 100)) hw hIJ hT
  simp only [← pow_mul U 2 110] at hcard
  obtain ⟨hrows,hpaths,hdeg⟩ := hcard
  refine ⟨hp.trans (Nat.le_mul_of_pos_right _ (by unfold degree; omega)),
    paper_trace_error huR ha le_rfl ?_⟩
  exact htail r hr le_rfl _ mass B degree (Real.sqrt_nonneg _) hrows
    (by unfold mass; positivity) hpaths (by unfold B; positivity) le_rfl hdeg

theorem asymRoundDegree {U steps t : ℕ} (hu : 8 ≤ U) (hs : steps ≤ U^2)
    (ht : t ≤ U^100) : 1 + t * (2 + 2*steps) ≤ U^104 := by
  have h1 : 1 ≤ U := by omega
  have h2 : 1 ≤ U^2 := one_le_pow₀ h1
  have h3 := Nat.mul_le_mul_left (U^2) hu
  have hx : 2 + 2*steps ≤ U^3 := by
    rw [pow_succ]
    omega
  have hy := Nat.mul_le_mul ht hx
  rw [← pow_add] at hy
  have hz : 1 ≤ U^(100+3) := one_le_pow₀ h1
  calc
    _ ≤ U^(100+3) * 2 := by omega
    _ ≤ U^(100+3) * U := Nat.mul_le_mul_left _ (by omega)
    _ = U^104 := (pow_succ _ _).symm

end Q484.TraceFull
