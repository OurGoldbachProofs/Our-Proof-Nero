import Q484.Quant.WordTail
import Q484.Quant.WordError
import Q484.Quant.WordSmall
import Q484.Quant.WordMainBound
import Q484.Stopping.PhysicalStationScale

namespace Q484.Quant
open Q484.Criterion Q484.Tensor Q484.Scales Q484.Smooth Q484.Stopping Filter NumberField Real
open scoped Classical NumberField

set_option maxRecDepth 4096
set_option maxHeartbeats 2800000 in
theorem physical_word_errors {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a α : ℝ} (ha : 0 < a) (hα : 0 < α)
    (C : ℝ) (E : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    {β γ η : ℝ} (hb : 0 < β) (hc : 0 ≤ γ) (hd : β+γ+3 < η) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let t := U^100
      let q := upperQ α (m i) (D i)
      let P := precision a (m i) (D i)
      let R := smoothR (m i)
      let b₀ := (2:ℝ)^(-((U:ℝ)^380))
      let tol := (2:ℝ)^(-((U:ℝ)^350))
      let Dhalf := 4 * (U:ℝ)^102
      let digits := (m i)^15
      let entryBound := (2:ℝ)^((m i)^12)
      0 < (m i:ℝ) ∧ 0 < q ∧ 0 < Dhalf ∧ (m i:ℝ)*Dhalf ≤ q ∧
      0 ≤ tol ∧ ((3/log 2)*tol + Dhalf⁻¹)*(U:ℝ)^102 ≤ 1 ∧
      tol < 1 ∧ (3/log 2)*tol + Dhalf⁻¹ < 1 ∧
      ∀ {F L I J : Type} [Field F] [NumberField F] [Field L] [NumberField L]
        [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ] [Fintype I] [Fintype J]
        {H m₀ N s₀ : ℕ} [Nonempty (sliceData H m₀ N s₀)]
        (s : Finset (Ideal (𝓞 F))) (d bits M r T₀ dim : ℕ) (y B₀ : ℝ),
        s.card ≤ Module.finrank ℚ F → Module.finrank ℚ F ≤ m i^E →
        H*N^m₀ ≤ 2^(U/2) → (m₀*s₀+2)*d ≤ m i^2 →
        Fintype.card I + Fintype.card J ≤ 2^(2*U) →
        1 ≤ bits → r ≤ 2^U → dim ≤ 2^U → 0 ≤ B₀ →
        ((waveIndices y).card:ℝ) * B₀ ≤ 2^T₀ →
        ((U + U*(m₀*s₀+1) + (M+1)*2 + (3*U+2*M+T₀+4)*(m₀*s₀) + 1 : ℕ):ℝ) ≤ (m i:ℝ)*R^C →
        let B := max 1 ((dim : ℝ)^(m₀*s₀+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
          (((waveIndices y).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B₀) +
            (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T₀+1) + 2 / (2 : ℝ)^bits))^(m₀*s₀))
        let ε := 1 / (2 : ℝ)^(U^400) * Real.sqrt (∑ a, ‖exactTest N s₀ m₀ H a‖^2)
        let gridSize := t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1
        let err₀ := discTraceError P R β γ η
        let Terms := ↥s × (V → Fin gridSize) × (F →ₐ[L] ℂ)
        let steps := m₀*s₀
        let Paths := StationPath steps I (I ⊕ J)
        let degree := 1 + t * (2 + 2 * steps)
        let pathCount := (Fintype.card Terms : ℝ) * (Fintype.card Paths : ℝ)^t
        let mass := pathCount * (2 * (2 * (digits : ℝ) + 1))^degree
        let loss := Real.sqrt (Fintype.card (StationStreams steps (Fintype.card (sliceData H m₀ N s₀)) t)) *
          (2 * (pathCount * ((degree : ℝ) * (2 / (2 : ℝ)^digits) * entryBound^degree)))
        m i ≤ digits * degree ∧ (U : ℝ) ≤ (U : ℝ)^2 ∧
        digits * degree ≤ 2^U ∧ Fintype.card Terms ≤ 2^U ∧
        loss + Real.sqrt (Fintype.card (StationStreams steps (Fintype.card (sliceData H m₀ N s₀)) t)) *
          (2 * mass / (2 : ℝ)^(m i)) ≤ b₀ ∧
        Real.sqrt (Fintype.card (SlicePaths H m₀ N s₀ t)) * (t * ε * (1 + ε) ^ t) +
          Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
            (Real.sqrt (Fintype.card (SlicePaths H m₀ N s₀ t)) * B ^ t) +
          (∑ _v ∈ s, ∑ _i : V → Fin gridSize, err₀) + b₀ ≤ tol := by
  filter_upwards [word_small h hk hα, word_tail h hk E V, word_error h hk ha hα C E V hb hc hd]
    with i hsmall htail herr
  intro U t q P R b₀ tol Dhalf digits entryBound
  obtain ⟨hm,hq,hD,hq',htol,hsmall₀,htol',hsmall'⟩ := hsmall
  refine ⟨hm,hq,hD,hq',htol,hsmall₀,htol',hsmall',?_⟩
  intro F L I J _ _ _ _ _ _ _ _ _ H m₀ N s₀ _ s d bits M r T₀ dim y B₀ hs hf hsize hdeg hi
    hbits hr hdim hB₀ hwave hW B ε gridSize err₀ Terms steps Paths degree pathCount mass loss
  obtain ⟨hw,hstep,_⟩ := physical_station_scale (s₀ := s₀) (U := U) hsize
  obtain ⟨hn,hprec,hcard,hdigits,hterms,hz⟩ := htail (L := L) (I := I) (J := J)
    s steps _ _ hs hf hstep hdeg hw hi
  have hB := word_main_bound hbits hr hdim hB₀ hwave hW
  exact ⟨hprec,hcard,hdigits,hterms,hz,herr s gridSize B hs hf hstep hw hn (le_max_left _ _) hB⟩

end Q484.Quant
