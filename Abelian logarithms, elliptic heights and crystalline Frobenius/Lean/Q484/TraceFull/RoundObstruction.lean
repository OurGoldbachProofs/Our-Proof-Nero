import Q484.TraceFull.RoundActual
import Q484.TraceFull.Contradiction
import Q484.TraceFull.Conclusion
import Q484.Criterion.PhysicalChain

namespace Q484.TraceFull
open Q484.Quant
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical NumberField

variable {F : Type} [Field F] [NumberField F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H m N s t : ℕ} {L σ : Type} [Fintype L]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem roundObstruction {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (coord : (sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → E)
    (stable : ∀ v ∈ places, ∀ i τ, good v i τ → good v i (conjEmbedding τ))
    (hy : ∀ v ∈ places, ∀ i τ, good v i τ → ∀ a b,
      coord a b (Y v i (conjEmbedding τ)) =
        star (coord a b (Y v i τ)))
    (r : ℕ) (B scale radius β η : ℝ) (hB : 1 ≤ B)
    (hw : (2 : ℝ)^(scale * radius^(β + η + 2)) + 2 / (2 : ℝ)^r ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + η + 2)) ≤ 2^r)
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
    (powSites : ∀ b (n k : ℕ), SiteSum (fun i => Fin n → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i) (Fin (n * k + 1)) (χ b n))
    (q : ℕ) (hd : 0 < (Fintype.card (sliceData H m N s))) (hprecisionPos : 0 < (precision : ℝ)) (hq : 0 < q)
    (delta : ℝ) (cmp : twoErrorAt (identityPower (m*s) (Fintype.card (sliceData H m N s)) t) value diam delta)
    {Index : Type*} (S : Finset Index) (cost density len : Index → ℝ)
    (C Hcost γ ε costScale data ideal δ : ℝ)
    (hstep : ∀ i ∈ S, cost i ≤ density i * C + len i * Hcost + len i * ε)
    (hu : ∑ i ∈ S, density i = 1) (hlen : ∑ i ∈ S, len i = 1 + 2 * γ)
    (hγ : 0 ≤ γ) (hdim : C + Hcost ≤ costScale + data + ε)
    (hgap : 1 ≤ costScale - 2 * Hcost)
    (hideal : (1 + γ) * costScale + data - δ ≤ ideal)
    (hslack : ε + (1 + 2 * γ) * ε + δ ≤ γ / 2)
    (tol Dhalf : ℝ) (hD : 0 < Dhalf)
    (hq' : precision * Dhalf ≤ q)
    (hY : (t : ℝ) * ideal ≤ value (identityPower (m*s) (Fintype.card (sliceData H m N s)) t))
    (hbaseEq : base = (t : ℝ) * ∑ i ∈ S, cost i)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ value (identityPower (m*s) (Fintype.card (sliceData H m N s)) t) +
      diam * (Real.log (Fintype.card (ChainEntries (m*s) (Fintype.card (sliceData H m N s)) t)) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) * (value (identityPower (m*s) (Fintype.card (sliceData H m N s)) t) +
      diam * (Real.log (Fintype.card (ChainEntries (m*s) (Fintype.card (sliceData H m N s)) t)) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < t * γ / 2)
    (a₀ u : ℝ) :
    let degree := 1 + t * (2 + 2*(m*s))
    let mass := (Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) : ℝ) * (Fintype.card (StationPath (m*s) I (I ⊕ J)) : ℝ)^t
    let coeffMass := mass * (2 * (2 * (r : ℝ) + 1))^degree
    let loss := Real.sqrt (Fintype.card (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t)) *
      (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^r) * B^degree)))
    precision ≤ r * degree →
    (∀ b, SiteSum (siteBasis (m*s) (Fintype.card (sliceData H m N s)) t)
      (PairedIndex r degree (↥places × L × (F →ₐ[ℚ] ℂ))) (φ b)) →
    diam * (log (Fintype.card (PairedIndex r degree (↥places × L × (F →ₐ[ℚ] ℂ)))) / log 2) ≤ overhead →
    a₀ + (2 : ℝ) ^ (-(u ^ 390)) + (loss +
      Real.sqrt (Fintype.card (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t)) *
        (2 * coeffMass / (2 : ℝ)^precision)) ≤ tol →
    TraceConclusion q t places scale radius β η u a₀ good (stationRead coord) Y
      (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘ streamEntries (m*s) (Fintype.card (sliceData H m N s)) t) →
    False := by
  intro degree mass coeffMass loss hprecision sumSites ho herr conclusion
  obtain ⟨lift,G,valid,hG,heval⟩ := conclusion
  obtain ⟨rounded,hZ,hr,_,models⟩ := roundPhysicalFinish (t := t)
    good places coord Y stable hy r B scale radius β η hB hw hw' φ diam base ha hb hn
    mask i₀ i₁ h₀ h₁ D P Q R A z hm hz hr he upper precision overhead value hvalue
    χ mult powSites hprecision sumSites ho lift valid
  rw [hbaseEq] at models
  let eqv := streamEntries (m*s) (Fintype.card (sliceData H m N s)) t
  refine identityContradiction hd rounded (G ∘ eqv.symm) precision q hprecisionPos hq hZ
    (fun j => hG (eqv.symm j)) value diam delta cmp S cost density len C Hcost γ ε
    costScale data ideal δ hstep hu hlen hγ hdim hgap hideal hslack overhead tol Dhalf
    hD hq' hY models ?_ htol hsmall size small budget
  rw [← frob_relabel eqv]
  have eq : (identityPower (m*s) (Fintype.card (sliceData H m N s)) t - rounded - (G ∘ eqv.symm)) ∘ eqv =
      (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘ eqv) - (rounded ∘ eqv) - G := by
    funext j
    simp only [Function.comp_apply, Pi.sub_apply, Equiv.symm_apply_apply]
  rw [eq]
  exact (heval (rounded ∘ eqv)).trans ((add_le_add le_rfl hr).trans herr)

end Q484.TraceFull
