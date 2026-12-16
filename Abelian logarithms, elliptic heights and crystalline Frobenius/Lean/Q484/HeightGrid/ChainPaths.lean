import Q484.HeightGrid.SitePaths
import Q484.Criterion.MaskedChain

namespace Q484.HeightGrid
open Q484.Criterion Q484.Readout Q484.Tensor Q484.Spectral Real
variable {F L V N X Y : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
  [Fintype N] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

set_option maxHeartbeats 3200000 in
theorem chain_paths {I H A σ : Type} [Fintype I] [DecidableEq I] [Fintype H] [Nonempty A]
    (places : Finset V) [Nonempty (↥places × N × (F →ₐ[L] ℂ))]
    (s d t m r : ℕ) (weight : ℝ)
    (model : V → N → (F →ₐ[L] ℂ) → X → Y → ℂ)
    (value : (((Fin t → X) × (Fin t → Y)) → ℝ) → ℝ)
    (base overhead β : ℝ)
    (e : ((Fin t → X) × (Fin t → Y)) ≃ ChainEntries s d t)
    (x y : X × Y → EndIndex s d) (word : X × Y → Fin s → Fin 2)
    (hpos : ∀ u i,
      let z := e.symm ((groupLegs s d t).symm u)
      let j := (z.1 i,z.2 i)
      x j = u (.inl 0) i ∧ y j = u (.inl 1) i ∧ word j = fun a => u (.inr a) i)
    (mask : σ → Option Bool) (i₀ i₁ : σ)
    (h₀ : mask i₀ = some false) (h₁ : mask i₁ = some true)
    (z : σ → ℂ) (masked : ∀ i b, mask i = some b → z i = if b then 1 else 0)
    (B : ℝ) (hB : 1 ≤ B)
    (hw : weight + 2 / (2 : ℝ)^r ≤ B) (hw' : weight ≤ 2^r)
    (hz : ∀ i, ‖z i‖ + 2 / (2 : ℝ)^r ≤ B) (hr : ∀ i, ‖z i‖ ≤ 2^r)
    (φ : A → ((∀ i, siteBasis s d t i) → ℂ) → ℝ)
    (χ : A → ∀ n : ℕ, ((∀ i, Fin n → siteBasis s d t i) → ℂ) → ℝ)
    (hn : ∀ b T, 0 ≤ φ b T)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (powSites : ∀ b (n u : ℕ), SiteSum (fun i => Fin n → siteBasis s d t i) (Fin (n * u + 1)) (χ b n))
    (diam : ℝ) (ha : 0 < diam) (hb : 0 ≤ base)
    (hv : ∀ Z, value Z = ⨆ b, diam * (log (φ b (fun j => (Z (e.symm ((groupLegs s d t).symm j)) : ℂ))) / log 2)) :
    let K := ↥places × N × (F →ₐ[L] ℂ)
    let deg := 1 + t*(2 + 2*s)
    let mass := (Fintype.card K : ℝ) * (Fintype.card (StationPath s I (I ⊕ H)) : ℝ)^t
    m ≤ r * deg →
    (∀ b, SiteSum (siteBasis s d t) (PairedIndex r deg K) (φ b)) →
    diam * (log (Fintype.card (PairedIndex r deg K)) / log 2) ≤ overhead →
    Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * ((deg : ℝ) * (2 / (2 : ℝ)^r) * B^deg))) +
      Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * (2 * (2 * (r : ℝ) + 1))^deg) / (2 : ℝ)^m) ≤ β →
    ∀ (D : K → (Fin s → Fin 2) → ℕ → Matrix I I σ)
      (P : K → (Fin s → Fin 2) → ℕ → Matrix I H σ)
      (Q : K → (Fin s → Fin 2) → ℕ → Matrix H I σ)
      (R : K → Matrix I (EndIndex s d) σ) (L' : K → Matrix (EndIndex s d) I σ),
    (∀ k : ↥places × N × (F →ₐ[L] ℂ), ∀ j,
      ((L' k).map z * gaugeProduct (fun i => (D k (word j) i).map z +
        (P k (word j) i).map z * (Q k (word j) i).map z) s * (R k).map z) (y j) (x j) =
      model k.1.val k.2.1 k.2.2 j.1 j.2) →
    (∀ b k (w : σ → ℂ), (∀ i c, mask i = some c → w i = if c then 1 else 0) →
      φ b (chainOutput (fun a i => (D k a i).map w + (P k a i).map w * (Q k a i).map w)
        ((R k).map w) ((L' k).map w)) ≤ exp (base * log 2 / diam)) →
    Nonempty (SitePaths places t m weight model value base overhead β) := by
  intro K deg mass hm sumSites ho budget D P Q R L' hmodel upper
  let position := fun j : ChainEntries s d t => fun i => ((e.symm j).1 i,(e.symm j).2 i)
  refine ⟨{ S := ChainSites s, B := siteBasis s d t, A := A, σ := σ
            reindex := e.trans (groupLegs s d t), I := StationPath s I (I ⊕ H), steps := s
            r := r, z := z, mask := mask, masked := masked
            left := fun k j p => L' k (y j) (p.1 0)
            right := fun k j p => R k (p.1 (Fin.last s)) (x j)
            fst := fun k j p i => maskLeft (D k (word j) i.rev.val) (P k (word j) i.rev.val) (p.1 i.castSucc) (p.2 i)
            snd := fun k j p i => maskRight (Q k (word j) i.rev.val) i₀ i₁ (p.2 i) (p.1 i.succ)
            he := ?_, hm := hm, φ := φ, χ := χ, mult := mult, sumSites := sumSites, powSites := powSites
            D := diam, hD := ha, hb := hb, ho := ho, hv := hv, bound := B, hw := hw, hw' := hw'
            hb' := hB, hz := hz, hr := hr, budget := budget, degenerate := ?_ }⟩
  · intro k j
    exact (maskedPathSum (fun k j => D k (word j)) (fun k j => P k (word j))
      (fun k j => Q k (word j)) R L' x y k j s mask i₀ i₁ h₀ h₁ z masked).trans (hmodel k j)
  · exact maskedGauge (ι := I) r deg diam base ha hb φ hn position _ mask
      (maskedChain D P Q R L' x y word position hpos mask i₀ i₁ h₀ h₁ φ base diam upper)

end Q484.HeightGrid

