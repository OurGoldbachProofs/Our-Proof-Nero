import Q484.General.CorrectedWordFamily
import Q484.General.VaryingCoset
import Q484.Local.WordUnused
import Q484.General.ResidualWaveRank
namespace Q484.General
open Q484.Local Q484.Upper Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Smooth Q484.Readout Matrix MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 7500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem varying_sampled_registers {F L X W Ξ Ω ι σ κ W₁ : Type}
    [Field F] [NumberField F] [Field L] [NumberField L] [Algebra L F] [Algebra L ℂ]
    [Fintype X] [DecidableEq X] [Fintype σ] [DecidableEq σ] {D : (F →ₐ[L] ℂ) → Type}
    [∀ φ, Fintype (D φ)] [∀ φ, DecidableEq (D φ)]
    [Fintype κ] [DecidableEq κ] [Fintype W₁] [DecidableEq W₁]
    {k₃ J N₁ n₀ a₁ r₂ d₁ unused : ℕ} {d₀ : (F →ₐ[L] ℂ) → ℕ} [NeZero N₁] {full : Finset σ}
    {q : Fin n₀ → ℕ} [∀ i, NeZero (N₁ * q i)]
    {H m N s n rows r liftRank bits U₀ M T k m₂ d size : ℕ}
    (G : Ideal (𝓞 F)) (places : Finset (Ideal (𝓞 F)))
    (g : ∀ φ : F →ₐ[L] ℂ, CosetInputs Ω X (D φ) κ W₁ k₃ m₂ J (d₀ φ) N₁ full q)
    (Z : Ω → Matrix X X F) (f : Ξ → ι → Ω) (weight : Ξ → ι → MvPolynomial W F) (S : Finset ι)
    (letters : Ξ → Matrix X X (MvPolynomial W F))
    (hletters : letters = fun l => ∑ j ∈ S, weight l j • (Z (f l j)).map C)
    (encode : Fin (m*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (U r₁ : ℕ) (x bound B : ℝ)
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (digitsOf : Fin (m*s) × Bool → ℤ → List Ξ)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (π : Ideal (𝓞 F) → Equiv.Perm X) (correction : Matrix X X F)
    (raw : Fin (m*s) × Bool → ℤ → Matrix X X (MvPolynomial W F))
    (lift : Ideal (𝓞 F) → Fin (m*s) × Bool → ℤ → Matrix X X F)
    (hraw : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      raw t z = ((digitsOf t z).map letters).prod)
    (r₀ μ B₂ b₂ α₂ : ℝ) (rankCost : ℕ)
    (hr₂ : 0 < r₂) (hr₀ : 0 < r₀) (hB₂ : 0 ≤ B₂)
    (hg : ∀ φ, (g φ).bound ≤ bound) (hM : ∀ φ j a i l, ‖(g φ).M j a i l‖ ≤ B₂)
    (herr : (rankCost : ℝ) * r₀^3 ≤ Fintype.card X)
    (hμ : 0 ≤ μ) (hb₂ : 0 ≤ b₂) (hα₂ : 0 ≤ α₂)
    (hdeg : ∀ l j, j ∈ S → (weight l j).totalDegree ≤ d₁)
    (hcoeff : ∀ (φ : F →ₐ[L] ℂ) l,
      (∑ j ∈ S, ∑ e ∈ (weight l j).support, ‖φ ((weight l j).coeff e)‖) ≤ μ)
    (split : ∀ (φ : F →ₐ[L] ℂ) t l, boundedLetter m₂ l →
      ∀ p ∈ S, let j := f (encode t l) p
      ∃ P E : Matrix X X ℂ, (Z j).map φ.toRingHom = (g φ).U₀ j + P + E ∧
        P.rank ≤ rankCost ∧ (∀ a b, ‖(g φ).U₀ j a b‖ ≤ b₂) ∧ ∀ a b, ‖E a b‖ ≤ α₂)
    (hfee : ∀ φ j, (g φ).cost j ≤ ⌊(Fintype.card X : ℝ) / r₀^3⌋₊)
    (hpadding : ∀ φ : F →ₐ[L] ℂ,
      let A₀ := (↥full → AddChar (faceBox (fun i => N₁*q i)) ℂ) × (↥full → D φ)
      let I₀ := ↥full → Fin (tileRows (d₀ φ) (∏ i, q i))
      let Y := JetIndex (fullᶜ).card J × (W₁ × (Fin k₃ → Fin N₁))
      let gap := Fintype.card ((Y × Fin a₁) × Fin r₂) - Fintype.card ((Y × A₀) × I₀)
      let fee := ⌊(Fintype.card X : ℝ) / r₀^3⌋₊
      let charge := k * (3 * 2^k) * (S.card * fee + (S.card * fee + gap))
      Fintype.card A₀ * ((Fintype.card I₀ + r₂ - 1) / r₂) ≤ a₁ ∧
      charge ≤ 2^(U^2) ∧ ((r₁ + (waveIndices x).card * charge : ℕ) : ℝ) ≤
        (Fintype.card (Fin a₁):ℝ)*Fintype.card (Fin r₂)*Fintype.card Y*((U:ℝ)^500)⁻¹)
    (hB : 1 ≤ B) (hb₁ : (μ * (max 1 (size : ℝ))^d₁ * b₂) + (μ * (max 1 (size : ℝ))^d₁ * α₂) ≤ B) (hk : 0 < k)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter m₂ l ∧ encode t l = q)
    (hrep : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters m₂ d).map (encode t))
    (height : WholeHeight bits U₀ M T r w c out input)
    (hrank : ∀ t (τ : F →+* ℂ), ((c t).map τ).rank ≤ r)
    (K : ↥places → Type) [∀ v, Field (K v)] (ρ : ∀ v, F →+* K v)
    (base : waveDomain m s x → Matrix X X F)
    (original sample : ∀ v, waveDomain m s x → Matrix X X (K v))
    (letter : Ξ → Matrix X X F) (localLetter : ∀ v, Ξ → Matrix X X (K v)) (cost : Ξ → ℕ)
    (hbase : ∀ z : waveDomain m s x, base z = ((digitsOf z.1.1 z.1.2).map letter).prod)
    (horig : ∀ v (z : waveDomain m s x), original v z = ((digitsOf z.1.1 z.1.2).map (localLetter v)).prod)
    (hlocal : ∀ v l, ((letter l).map (ρ v) - localLetter v l).rank ≤ cost l)
    (hword : ∀ z : waveDomain m s x, ((digitsOf z.1.1 z.1.2).map cost).sum ≤ unused)
    (hlocalCost : unused * n + 2 * rows * Fintype.card X ≤ liftRank * n)
    (hliftRank : ∀ v (z : waveDomain m s x), ((lift v.val z.1.1 z.1.2).map (ρ v)).rank ≤
      ((base z).map (ρ v) - original v z + sample v z * (1 - (waveShear (π v.val) correction).map (ρ v))).rank)
    (hn : 0 < n) (hcorrection : (1 - correction).rank * n ≤ 2 * rows * Fintype.card X)
    (hcost : (r + (waveIndices x).card * liftRank) * n + 2 * rows * Fintype.card X ≤ r₁ * n)
    (entryBound cap err scaleBound coeffMass liftBound : ℝ) (digits width : ℕ)
    (hb : 0 ≤ bound) (hs : 0 ≤ scaleBound)
    (hmass : 0 ≤ coeffMass) (hlb : 0 ≤ liftBound)
    (hwidth : ⌊(Fintype.card (Fin a₁):ℝ)*Fintype.card (Fin r₂)*Fintype.card (JetIndex (fullᶜ).card J × (W₁ × (Fin k₃ → Fin N₁)))*((U:ℝ)^500)⁻¹⌋₊ ≤ width)
    (hentry : cap + 2 / (2 : ℝ)^digits ≤ entryBound) (hdigits : cap ≤ 2^digits) :
    let shift := fun v t z => waveShear (π v) (raw t z)
    let corr := fun (v : Ideal (𝓞 F)) (_ : Fin (m*s) × Bool) (_ : ℤ) => waveShear (π v) correction
    let op := fun v t z => shift v t z * (corr v t z).map C + (lift v t z).map C
    let poly := fun v t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W F) • op v t (u t j)) + (c t).map C
    let term := fun v => sliceMatrix (poly v) word (out.map C) (input.map C)
    let opBound := coeffMass * (max 1 (size : ℝ)) ^ d + liftBound
    let dim := Fintype.card X
    let δ := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      (((k * (3 * 2^k) : ℕ) : ℝ) * (dim * B)^(k * (3 * 2^k)) * (μ * (max 1 (size : ℝ))^d₁ * α₂) + 0))
    let R := (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * opBound) +
      (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U₀+2*M+T+1) + 2 / (2 : ℝ)^bits) + δ) +
      scaleBound * (2^M + 2 / (2 : ℝ)^bits) + (2^M + 2 / (2 : ℝ)^bits)
    let coreBound := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      ((Fintype.card (JetIndex (fullᶜ).card J × (W₁ × (Fin k₃ → Fin N₁))):ℝ) * (μ * (max 1 (size : ℝ))^d₁ * B₂))^(k * (3 * 2^k)))
    ((dim : ℝ) * bound + 1)^2 * R + coreBound ≤ cap →
    (dim : ℝ) * R * ((dim : ℝ)^(m*s) * ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ err →
    (∀ v ∈ places, ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ i l,
      ((shift v t z * (corr v t z).map C : Matrix X X (MvPolynomial W F)) i l).totalDegree ≤ d) →
    (∀ v ∈ places, ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ (τ : F →ₐ[ℚ] ℂ) i l,
      ∑ e ∈ ((shift v t z * (corr v t z).map C : Matrix X X (MvPolynomial W F)) i l).support,
        ‖τ (((shift v t z * (corr v t z).map C : Matrix X X (MvPolynomial W F)) i l).coeff e)‖ ≤ coeffMass) →
    (∀ v ∈ places, ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ (τ : F →ₐ[ℚ] ℂ) i l, ‖τ (lift v t z i l)‖ ≤ liftBound) →
    ∀ a ∈ G, a ≠ 0 → (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ scaleBound) →
      ∀ v ∈ places, ∀ (node : W → Fin size) (φ : F →ₐ[L] ℂ),
        RegisterModel (JetIndex (fullᶜ).card J × (W₁ × (Fin k₃ → Fin N₁))) (Fin r₂) H m N s (Fintype.card (Fin a₁)) digits width entryBound cap err
          ((algebraMap (𝓞 F) F a • (term v).map (eval (fun i => ((node i).val : F)))).map φ) := by
  have fiber := varying_coset_fiber (L:=L) (size:=size) (d:=d₁) (U:=U) (r₁:=r₁) (x:=x) (a:=a₁)
    g Z encode f weight S letters hletters hr₂ hb hB₂ hg hM rankCost r₀ hr₀ herr hμ hb₂ hα₂
    hdeg hcoeff split hfee hpadding
  have hunused := wordUnused ρ base original (fun z : waveDomain m s x => digitsOf z.1.1 z.1.2)
    letter localLetter cost hbase horig hlocal hword
  have hlrank (v) (hv : v ∈ places) := residual_wave_rank (ρ ⟨v,hv⟩) (π v) base
    (original ⟨v,hv⟩) (sample ⟨v,hv⟩) correction (lift v) u hu (hunused ⟨v,hv⟩)
    hn hcorrection hlocalCost (hliftRank ⟨v,hv⟩)
  exact corrected_word_family (L:=L) (size:=size) (d:=d) (liftRank:=liftRank)
    G places letters encode U r₁ x bound (μ * (max 1 (size : ℝ))^d₁ * B₂) (μ * (max 1 (size : ℝ))^d₁ * b₂) (μ * (max 1 (size : ℝ))^d₁ * α₂) B out input w c digitsOf u π correction raw lift
    hraw fiber hB (by positivity) hb₁ hk hu hmem hrep height hrank hlrank hn hcorrection hcost
    entryBound cap err scaleBound coeffMass liftBound digits width hb (by positivity) hs hmass hlb
    hwidth hentry hdigits
end Q484.General
