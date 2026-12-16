import Q484.Quant.StationWavePrepared
import Q484.Quant.StationRawCost
import Q484.Quant.StationWaveEnvelope
import Q484.Quant.LocalStationsEnvelope

namespace Q484.Quant
open Q484.Mixed Q484.Local Q484.Tensor Q484.Smooth NumberField MvPolynomial
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]

set_option maxHeartbeats 1300000 in
theorem station_paper_inputs {Row Drow J V : Type} [Fintype Row] [Fintype Drow] [Fintype V] [Nonempty Row] [Nonempty Drow] {rows window : ℕ}
    (places : Finset (Ideal (𝓞 F))) (y : ℝ) (bits : ℕ)
    (index : Fin (rows*window) × Bool → ℕ → ℤ)
    (w : Fin (rows*window) × Bool → ℕ → F)
    (offset : Fin (rows*window) × Bool → Matrix (Row × Drow) (Row × Drow) F)
    (out : Matrix J (Row × Drow) F) (input : Matrix (Row × Drow) J F)
    (hindex : ∀ t k, k ∈ waveIndices y → |index t k| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊)
    (hw : ∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w t k))
    (hoff : ∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (offset t i j))
    (hout : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j))
    (hi : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j))
    {r U M T : ℕ}
    (hw' : ∀ t k (τ : F →+* ℂ), ‖τ (w t k)‖ ≤ 1 + 2 / (2 : ℝ)^bits)
    (hoff' : ∀ t (τ : F →+* ℂ) i j, ‖τ (offset t i j)‖ ≤ (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
      (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))
    (hout' : ∀ τ : F →+* ℂ, ∀ i j, ‖τ (out i j)‖ ≤ 2^M + 2 / (2 : ℝ)^bits)
    (hi' : ∀ τ : F →+* ℂ, ∀ i j, ‖τ (input i j)‖ ≤ 2^M + 2 / (2 : ℝ)^bits)
    {p block rawBits waveRows d : ℕ} {waveH P waveA Hbudget : ℝ}
    {L R c : ℝ} {m degree prec : ℕ}
    (hrows : rows * window + 1 ≤ U) (hrank : Fintype.card (Row × Drow) ≤ 2^(U/2))
    (hd : d ≤ m^degree) (hm : (m:ℝ) ≤ L)
    (hsupport : ∀ n g : ℕ, n ≤ 2^U → g ≤ m^degree →
      Real.log (((n:ℝ)+1) * ((g:ℝ)+1)^Fintype.card V) ≤ m)
    (hsize : ∀ b : ℕ, b ≤ U → ((b+2:ℕ):ℝ) ≤ R)
    (hprime : 1 < p) (hL : 1 ≤ L) (hh : Hbudget ≤ L)
    {mass Hrow : ℝ} (hrow : 0 ≤ Hrow)
    (hball : ballThreshold F + block * Hrow ≤ rawBits * Real.log 2)
    (hcost : (2 : ℝ)^mass * max 1 ((block.factorial : ℝ)^waveRows * (2 : ℝ)^rawBits) ≤ (2 : ℝ)^waveH)
    (ha : waveA ≤ L) (hH : waveH ≤ L)
    (hP : P ≤ L) (hr : r ≤ 2^U) (hbits : prec+U+(2*U+2*M+T+1)+4 ≤ bits)
    (hwave : (waveIndices y).card ≤ 2^U) (hbm : (bits : ℝ) ≤ mass)
    (hl : (bits : ℝ) ≤ L)
    (hR : 106 + 8 * Real.log p ≤ R) (hscale : L ≤ P * R^c)
    (packets : waveDomain rows window y → Matrix (Row × Drow) (Row × Drow) (MvPolynomial V F))
    (hp : ∀ u i j, (packets u i j).totalDegree ≤ d)
    (perm : Ideal (𝓞 F) → Equiv.Perm (Row × Drow))
    (correction : Matrix (Row × Drow) (Row × Drow) F)
    (lift : Ideal (𝓞 F) → Fin (rows*window) × Bool → ℤ → Matrix (Row × Drow) (Row × Drow) F) :
    let shift := fun v t z => waveShear (perm v) (letterRaw packets t z)
    let op := fun v t z => shift v t z * (waveShear (perm v) correction).map C + (lift v t z).map C
    WaveOpEnvelope (m₀ := rows) (s₀ := window) y places p waveH P block rawBits waveRows waveA Hbudget op →
    let poly := fun v t =>
      (∑ k ∈ waveIndices y, (C (w t k) : MvPolynomial V F) • op v t (index t k)) + (offset t).map C
    ∃ coef : ℝ, (coef + Real.log (((Fintype.card (Row × Drow) : ℝ)+1) * ((d:ℝ)+1)^Fintype.card V)) * ((rows*window+2 : ℕ) : ℝ) ≤ P * R^(c+2) ∧
    (∀ v ∈ places, ∀ t i j, (poly v t i j).totalDegree ≤ d) ∧
    ∀ v ∈ places, jointEnvelope (K := F) (fun x =>
      (∃ z i j r, (poly v z i j).coeff r = x) ∨
      (∃ i j r, (C (out i j) : MvPolynomial V F).coeff r = x) ∨
      (∃ i j r, (C (input i j) : MvPolynomial V F).coeff r = x))
      coef := by
  obtain ⟨hb, hf, ht⟩ := station_raw_cost (F := F) ((Nat.cast_nonneg bits).trans hbm) hrow hball hcost hH
  have hcard := hrank.trans (Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.div_le_self U 2))
  have hwaveLog : Real.log (((waveIndices y).card : ℝ)+1) ≤ L := by
    simpa using (hsupport _ 0 hwave (Nat.zero_le _)).trans hm
  have hx := (hsupport _ d hcard hd).trans hm
  have hi'₀ := (hsupport _ 0 hcard (Nat.zero_le _)).trans hm
  have hi'₁ : Real.log ((Fintype.card (Row × Drow) : ℝ)+1) ≤ L := by simpa using hi'₀
  have hI : Real.log (Fintype.card (Row × Drow) : ℝ) ≤ L :=
    (Real.log_le_log (by positivity) (le_add_of_nonneg_right zero_le_one)).trans hi'₁
  exact station_wave_prepared (rows := rows) (window := window) (c := c) (p := p)
    (block := block) (rawBits := rawBits) (waveRows := waveRows) (M := M) (T := T)
    places y bits index w offset out input hindex hw hoff hout hi hw' hoff' hout' hi'
    hprime hL hb hh hf ha hH ht hI hP hr (by omega) hwaveLog hl hx
    (hsize _ (Nat.le_of_succ_le hrows)) hR hscale packets hp perm correction lift

end Q484.Quant
