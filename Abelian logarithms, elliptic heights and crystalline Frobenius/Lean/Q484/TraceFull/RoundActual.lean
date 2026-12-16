import Q484.TraceFull.RoundFinish
import Q484.Criterion.PhysicalChain

namespace Q484.TraceFull
open Q484.Quant
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H m N s t : ℕ} {V L σ : Type} [Fintype L]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem roundPhysicalFinish {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (good : V → L → (F →ₐ[ℚ] ℂ) → Prop) [∀ v i, DecidablePred (good v i)]
    (places : Finset V) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (coord : (sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (Y : V → L → (F →ₐ[ℚ] ℂ) → E)
    (stable : ∀ v ∈ places, ∀ i τ, good v i τ → good v i (conjEmbedding τ))
    (hy : ∀ v ∈ places, ∀ i τ, good v i τ → ∀ a b,
      coord a b (Y v i (conjEmbedding τ)) =
        star (coord a b (Y v i τ)))
    (r : ℕ) (B scale radius β γ : ℝ) (hB : 1 ≤ B)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^r ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^r)
    {Systems : Type} [Nonempty Systems]
    (φ : Systems → (((i : ChainSites (m*s)) → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i) → ℂ) → ℝ)
    (diam base : ℝ) (ha : 0 < diam) (hb : 0 ≤ base) (hn : ∀ b T, 0 ≤ φ b T)
    (mask : σ → Option Bool) (i₀ i₁ : σ) (h₀ : mask i₀ = some false) (h₁ : mask i₁ = some true)
    (D : ↥places × L × (F →ₐ[ℚ] ℂ) → (Fin (m*s) → Fin 2) → ℕ → Matrix I I σ)
    (P : ↥places × L × (F →ₐ[ℚ] ℂ) → (Fin (m*s) → Fin 2) → ℕ → Matrix I J σ)
    (Q : ↥places × L × (F →ₐ[ℚ] ℂ) → (Fin (m*s) → Fin 2) → ℕ → Matrix J I σ)
    (R : ↥places × L × (F →ₐ[ℚ] ℂ) → Matrix I (EndIndex (m*s) (Fintype.card (sliceData H m N s))) σ)
    (A : ↥places × L × (F →ₐ[ℚ] ℂ) → Matrix (EndIndex (m*s) (Fintype.card (sliceData H m N s))) I σ)
    (z : σ → ℂ) (hm : ∀ i b, mask i = some b → z i = if b then 1 else 0)
    (hz : ∀ i, ‖z i‖ + 2 / (2 : ℝ)^r ≤ B) (hr : ∀ i, ‖z i‖ ≤ 2^r)
    (he : ∀ (k : ↥places × L × (F →ₐ[ℚ] ℂ)) (j : SliceSlot H m N s), good k.1.val k.2.1 k.2.2 → ((A k).map z * gaugeProduct (fun i =>
        (D k (sliceWord H m N s j) i).map z + (P k (sliceWord H m N s j) i).map z *
        (Q k (sliceWord H m N s j) i).map z) (m*s) * (R k).map z)
        (sliceOutput H m N s j) (sliceInput H m N s j) =
        coord j.1 j.2 (Y k.1.val k.2.1 k.2.2))
    (upper : ∀ b k (w : σ → ℂ), (∀ i c, mask i = some c → w i = if c then 1 else 0) →
      φ b (chainOutput (fun u i => (D k u i).map w + (P k u i).map w * (Q k u i).map w)
        ((R k).map w) ((A k).map w)) ≤ exp (base * log 2 / diam))
    (precision : ℕ) (overhead : ℝ)
    (value : (ChainEntries (m*s) (Fintype.card (sliceData H m N s)) t → ℝ) → ℝ)
    (hvalue : ∀ U, value U = ⨆ b, diam * (log (φ b (grouped (m*s) (Fintype.card (sliceData H m N s)) t U)) / log 2))
    (χ : Systems → ∀ n : ℕ, (((i : ChainSites (m*s)) → Fin n → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i) → ℂ) → ℝ)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (powSites : ∀ b (n k : ℕ), SiteSum (fun i => Fin n → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i) (Fin (n * k + 1)) (χ b n)) :
    let degree := 1 + t * (2 + 2*(m*s))
    let mass := (Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) : ℝ) * (Fintype.card (StationPath (m*s) I (I ⊕ J)) : ℝ)^t
    let coeffMass := mass * (2 * (2 * (r : ℝ) + 1))^degree
    let loss := Real.sqrt (Fintype.card (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t)) *
      (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^r) * B^degree)))
    precision ≤ r * degree →
    (∀ b, SiteSum (siteBasis (m*s) (Fintype.card (sliceData H m N s)) t)
      (PairedIndex r degree (↥places × L × (F →ₐ[ℚ] ℂ))) (φ b)) →
    diam * (log (Fintype.card (PairedIndex r degree (↥places × L × (F →ₐ[ℚ] ℂ)))) / log 2) ≤ overhead →
    ∀ lift : V → L → F,
      (∀ v ∈ places, ∀ i,
      ∀ τ ∈ Finset.univ.filter (good v i),
        ‖τ (lift v i)‖ ≤ (2 : ℝ)^(scale * radius^(β + γ + 2))) →
    ∃ rounded : ChainEntries (m*s) (Fintype.card (sliceData H m N s)) t → ℝ,
      (∀ j, ∃ n : ℤ, rounded j = (n : ℝ) / 2 ^ precision) ∧
      ‖(∑ v ∈ places, ∑ i : L, ∑ τ ∈ Finset.univ.filter (good v i),
        τ (lift v i) • sampleTensorFrob (stationRead coord) t (Y v i τ)) -
          traceVector (rounded ∘ streamEntries (m*s) (Fintype.card (sliceData H m N s)) t)‖ ≤
        loss + Real.sqrt (Fintype.card (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t)) *
          (2 * coeffMass / (2 : ℝ)^precision) ∧
      value rounded ≤ base + overhead ∧
      Nonempty (ModelData (ChainEntries (m*s) (Fintype.card (sliceData H m N s)) t)
        rounded (value rounded) base overhead) := by
  intro degree mass coeffMass loss hprecision sumSites ho lift valid
  obtain ⟨u,v,w,d,p,e,pos,hd,hp,hzero,hstar,hmain,hcoeff,happrox⟩ :=
    roundPhysicalNetwork (t := t) good places coord Y stable hy r B scale radius β γ
      hB hw hw' φ diam base ha hb hn mask i₀ i₁ h₀ h₁ D P Q R A z hm hz hr he upper lift valid
  have hmass : 0 ≤ coeffMass := by
    unfold coeffMass mass
    positivity
  exact roundFinish (m*s) (Fintype.card (sliceData H m N s)) t precision value diam overhead
    degree r u v hprecision w d hd p e hp hzero hstar pos φ χ mult sumSites powSites
    base ha hb ho hmain hvalue _ coeffMass loss hmass hcoeff happrox

end Q484.TraceFull
