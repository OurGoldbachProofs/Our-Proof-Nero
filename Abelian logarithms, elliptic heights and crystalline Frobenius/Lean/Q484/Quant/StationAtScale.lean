import Q484.Quant.StationAfterSelection
import Q484.Quant.ActualTraceScale
import Q484.Quant.DiscNodeCoeff
namespace Q484.Quant
open Q484.Smooth Q484.Criterion NumberField Q484.Spectral Q484.Tensor Q484.Readout Polynomial Real Q484.Main Q484.Stopping
open Q484.Local Q484.Division Q484.Upper IsDedekindDomain
open scoped Classical NumberField

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
set_option maxRecDepth 4096
set_option autoImplicit false
set_option maxHeartbeats 11000000
open Q484.Scales Q484.MovingCompare Filter

def StationAtScale (k p l e d m u₀ copies : ℕ) (B C₀ B₁ C₁ D₁ γ ε accuracy radius : ℝ) (q : ℕ) (a₀ : ℝ) : Prop :=
    ∀ (τ : ℂ) (U : Matrix ι ι ℂ) (a : ι → ℤ)
    (f : MvPolynomial ι ℚ) (x : ι → K)
    (Φ : PowerSpace ι k →L[ℂ] ℂ) (S : Set ((Fin k → Letter ι) → ℤ))
    (primes : Finset ℕ) (aux D : ℕ)
    {F A : Type} [Field F] [NumberField F]
    (height rows sizeN window : ℕ)
    (places : Finset (Ideal (RingOfIntegers F)))
    (deg : ℕ)
    {State : Type} [Fintype State] [DecidableEq State]
    (ops : Ideal (𝓞 F) → Fin (rows*window) × Bool → Matrix State State (MvPolynomial ι F))
    (out : Matrix (sliceEndpoint height rows sizeN window) State F)
    (input : Matrix State (sliceEndpoint height rows sizeN window) F),
    let term := fun v => sliceMatrix (ops v) word (out.map MvPolynomial.C) (input.map MvPolynomial.C)
    ∀ {Systems I J : Type} {groups ρ : ℕ} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty Systems]
    {G : Type} [Field G] [NumberField G] [Algebra G F] [FiniteDimensional G F] [Algebra G ℂ]
    [DecidablePred (pairedProlongation (F := F) G)]
    [hne : Nonempty (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ))]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (hover : ∀ v ∈ places, v.IsPrime ∧ v.LiesOver (Ideal.span {(p : ℤ)}))
    (hf : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m ^ l : ℕ) : ℝ)^e)
    (hw : 0 < Fintype.card (sliceData height rows sizeN window))
    (hw' : 2^(rows*window) * Fintype.card (sliceData height rows sizeN window) ≤ 2^(u₀/2))
    (hdeg : deg ≤ m^d)
    (hi : Fintype.card (Fin groups × (I × J)) + Fintype.card (Fin ρ) ≤ 2^(2*u₀))
    (hs : StationAfterSelection (hne := hne) (A := A) (G := G) (Z := Z) (Systems := Systems)
        (I := I) (J := J) (groups := groups) (ρ := ρ) τ U a f x Φ S primes aux D
        height rows sizeN window copies m q accuracy a₀ places deg term)
    (P : ((ChainEntries (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies) → ℝ) → ℝ) (diam delta : ℝ) (cmp : twoErrorAt (identityPower (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies) P diam delta)
    (s : Finset A) (cost u len : A → ℝ) (C H scale data ideal : ℝ)
    (hstep : ∀ i ∈ s, cost i ≤ u i * C + len i * H + len i * ε)
    (hu : ∑ i ∈ s, u i = 1) (hlen : ∑ i ∈ s, len i = 1 + 2 * γ)
    (hdim : C + H ≤ scale + data + ε)
    (hgap : 1 ≤ scale - 2 * H)
    (hideal : (1 + γ) * scale + data - 4 * γ * ((u₀:ℝ)^3)⁻¹ * (rows * window : ℕ) ≤ ideal)
    (hdiam' : diam ≤ u₀) (hdelta : delta ≤ (u₀:ℝ)^2)
    (hplane : let z := (copies:ℝ) * ideal + diam * (copies * (3 * ((rows*window:ℕ):ℝ) +
        2 * (log (Fintype.card (sliceData height rows sizeN window)) / log 2)))
      0 ≤ z ∧ z ≤ (u₀:ℝ)^102)
    (hY : P (identityPower (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies) = (copies : ℝ) * ideal)
    (imag : G) (himag : imag ^ 2 = -1)
    (φ : Systems → (((i : ChainSites (rows * window)) → siteBasis (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies i) → ℂ) → ℝ)
    (χ : Systems → ∀ n : ℕ, (((i : ChainSites (rows * window)) → Fin n → siteBasis (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies i) → ℂ) → ℝ)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (sumSites : ∀ b, SiteSum (siteBasis (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies) (PairedIndex (m^7) (1 + copies * (2 + 2*(rows * window))) (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ))) (φ b))
    (powSites : ∀ b (n k : ℕ), SiteSum (fun i => Fin n → siteBasis (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies i)
      (Fin (n * k + 1)) (χ b n))
    (base : ℝ) (hdiam : 0 < diam) (hbase : 0 ≤ base)
    (hbaseEq : base = (copies : ℝ) * ∑ i ∈ s, cost i)
    (hP : ∀ Y, P Y = ⨆ b, diam * (log (φ b (grouped (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies Y)) / log 2))
    (hacc : 0 < accuracy) (hrad : 2 ≤ radius)
    (hdegree : radius ^ (-C₁) * (Module.finrank ℚ G : ℝ) < 2)
    
    (deg₀ : ℕ) (coef : ℝ)
    (hdeg₀ : (((rows*window+2)*deg₀ : ℕ):ℝ) ≤ (m:ℝ) * radius^C₀)
    (hcoef : (coef + Real.log (((Fintype.card State : ℝ)+1) * ((deg₀ : ℝ)+1)^Fintype.card ι)) * ((rows*window+2 : ℕ) : ℝ) ≤ accuracy * radius^C₀)
    (hterm : ∀ v ∈ places, ∀ z x y, (ops v z x y).totalDegree ≤ deg₀)
    (henv : ∀ v ∈ places, jointEnvelope (K := F) (fun x =>
        (∃ z i j r, (ops v z i j).coeff r = x) ∨
        (∃ i j r, (MvPolynomial.C (out i j) : MvPolynomial ι F).coeff r = x) ∨
        (∃ i j r, (MvPolynomial.C (input i j) : MvPolynomial ι F).coeff r = x)) coef)
    (coord : (sliceWords rows window × sliceEndpoint height rows sizeN window) →
      sliceEndpoint height rows sizeN window → Z →L[ℂ] ℂ)
    (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (X Y : Ideal (RingOfIntegers F) → (ι → Fin (copies * ((0 + 1) * deg) + 1)) →
      (F →ₐ[ℚ] ℂ) → Z)
    (site : ∀ v ∈ places, ∀ i, ∀ (σ : F →ₐ[ℚ] ℂ) r c,
      σ (MvPolynomial.eval (fun l => ((i l).val : F)) (term v r c)) = coord r c (X v i σ))
    (gap : ℝ) (hg0 : 0 ≤ gap) (hg1 : gap ≤ 1)
    (he : ∀ v ∈ places, ∀ i, ∀ j ∈ Finset.univ.filter (pairedProlongation (F := F) G), ‖X v i j - Y v i j‖ ≤ gap)
    (hwidth : height * sizeN^rows ≤ 2^u₀)
    (hrow : rows*window ≤ u₀)
    (hX : ∀ v ∈ places, ∀ i σ, ‖X v i σ‖ + 1 ≤ (2:ℝ)^(accuracy * radius^C₀))
    (hGap : gap ≤ (2:ℝ)^(-(accuracy * radius^D₁)))
    (hy : ∀ v ∈ places, ∀ i (ψ : F →ₐ[G] ℂ) a b,
      coord a b (Y v i (conjEmbedding (ψ.restrictScalars ℚ))) =
        star (coord a b (Y v i (ψ.restrictScalars ℚ))))
    (hφ : ∀ b W, 0 ≤ φ b W)
    (c : (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ)) → ℕ → Fin 2 → Fin groups → Matrix J J ℂ)
    (matrixCorrection : (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ)) → ℕ → Fin 2 → Matrix (Fin groups × (I × J)) (Fin groups × (I × J)) ℂ)
    (right : (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ)) → Matrix (Fin groups × (I × J)) (EndIndex (rows*window) (Fintype.card (sliceData height rows sizeN window))) ℂ)
    (left : (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ)) → Matrix (EndIndex (rows*window) (Fintype.card (sliceData height rows sizeN window))) (Fin groups × (I × J)) ℂ)
    (hcNorm : ∀ k j b h i l, ‖c k j b h i l‖ ≤ (2 : ℝ)^(accuracy * radius^(B₁ + C₁ + 2)))
    (hRank : ∀ k j b, (matrixCorrection k j b).rank ≤ ρ)
    (hCorrection : ∀ k j b i l, ‖matrixCorrection k j b i l‖ ≤ (2 : ℝ)^(accuracy * radius^(B₁ + C₁ + 2)))
    (hrightNorm : ∀ k i l, ‖right k i l‖ ≤ (2 : ℝ)^(accuracy * radius^(B₁ + C₁ + 2)))
    (hleftNorm : ∀ k i l, ‖left k i l‖ ≤ (2 : ℝ)^(accuracy * radius^(B₁ + C₁ + 2)))
    (hchain : ∀ k (j : SliceSlot height rows sizeN window),
      (left k * gaugeProduct (fun i => assignedBlocks (repeatedInput I
        (c k i (chainLetter (sliceWord height rows sizeN window j) i))) +
        matrixCorrection k i (chainLetter (sliceWord height rows sizeN window j) i))
        (rows*window) * right k) (sliceOutput height rows sizeN window j) (sliceInput height rows sizeN window j) =
        coord j.1 j.2 (Y k.1.val k.2.1 (k.2.2.restrictScalars ℚ)))
    (repeatCount : ℕ) (hrep : 0 < repeatCount)
    (ψ : Systems → ∀ n : ℕ, ((∀ i, Fin (n * (copies*(rows*window)*((repeatCount-1)^2)) + 1) × (Fin n → siteBasis (rows*window) (Fintype.card (sliceData height rows sizeN window)) copies i)) → ℂ) → ℝ)
    (mono : ∀ b n (W : ∀ i, Matrix (Fin n → siteBasis (rows*window) (Fintype.card (sliceData height rows sizeN window)) copies i)
      (Fin (n * (copies*(rows*window)*((repeatCount-1)^2)) + 1) × (Fin n → siteBasis (rows*window) (Fintype.card (sliceData height rows sizeN window)) copies i)) ℂ) V, χ b n (contractSites W V) ≤ ψ b n V)
    (add : ∀ b n U, ψ b n (blockTensor U) = ∑ j, χ b n (U j))
    (nonneg : ∀ b n T, 0 ≤ χ b n T)
    (scalar : ∀ b n (c : ℂ) T, χ b n (c • T) ≤ χ b n T)
    (bound : ∀ b (U : (Fin (rows*window) → Fin 2) → ℕ →
        Matrix (Fin (packingBound groups repeatCount (rows*window)) × J) (Fin (packingBound groups repeatCount (rows*window)) × J) ℂ)
      (D : (Fin (rows*window) → Fin 2) → ℕ → Matrix (gaugeRepeatState I J groups repeatCount (rows*window)) (gaugeRepeatState I J groups repeatCount (rows*window)) ℂ)
      (right' : Matrix (gaugeRepeatState I J groups repeatCount (rows*window)) (EndIndex (rows*window) (Fintype.card (sliceData height rows sizeN window))) ℂ)
      (left' : Matrix (EndIndex (rows*window) (Fintype.card (sliceData height rows sizeN window))) (gaugeRepeatState I J groups repeatCount (rows*window)) ℂ),
      (∀ (i : Fin (rows*window)) (w w' : Fin (rows*window) → Fin 2), w i = w' i →
        U w i.val = U w' i.val ∧ D w i.val = D w' i.val) →
      (∀ w (i : Fin (rows*window)), (D w i.val).rank ≤ ρ) →
      φ b (chainOutput (fun w j => Matrix.kronecker (1 : Matrix (Fin repeatCount × I) (Fin repeatCount × I) ℂ)
        (U w j) + D w j) right' left') ≤ exp (base * log 2 / diam)),
    ∃ N : ℕ, 0 < N ∧ N ≤ sampledIndex S primes aux ^ D ∧
      ∃ t : TraceData (MvPolynomial.aeval x f) (equationSpace ℂ S) Φ
        (fun _ : Option (ι → Fin N) => 1)
        (fun i => MvPolynomial.aeval (gridPoint a i) f) (gridJet k τ U f a) none
        ((2:ℝ)^((sampledIndex S primes aux)^4))⁻¹, TraceCongruences t

end Q484.Quant
