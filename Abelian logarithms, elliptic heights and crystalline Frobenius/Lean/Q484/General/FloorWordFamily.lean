import Q484.General.CorrectedWordFamily
import Q484.General.PhysicalTotalRank
namespace Q484.General
open Q484.Local Q484.Upper Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Smooth Q484.Readout Matrix MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 7500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem floor_word_family {F L X Core A Rep W Ξ : Type}
    [Field F] [NumberField F] [Field L] [NumberField L] [Algebra L F] [Algebra L ℂ]
    [Fintype X] [DecidableEq X] [Fintype Core] [DecidableEq Core]
    [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
    {H m N s n rows r unused bits U₀ M T k m₂ d size : ℕ}
    (G : Ideal (𝓞 F)) (places : Finset (Ideal (𝓞 F)))
    (letters : Ξ → Matrix X X (MvPolynomial W F))
    (encode : Fin (m*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (U : ℕ) (x bound B₁ b₁ α B : ℝ)
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (digitsOf : Fin (m*s) × Bool → ℤ → List Ξ)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (π : Ideal (𝓞 F) → Equiv.Perm X) (correction : Matrix X X F)
    (raw : Fin (m*s) × Bool → ℤ → Matrix X X (MvPolynomial W F))
    (lift : Ideal (𝓞 F) → Fin (m*s) × Bool → ℤ → Matrix X X F)
    (hraw : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      raw t z = ((digitsOf t z).map letters).prod)
    (fiber :
      let loss := 2 * rows * Fintype.card X / n
      let r₁ := r + (waveIndices x).card * (unused + loss) + (loss + 1)
      ∀ (node : W → Fin size) (φ : F →ₐ[L] ℂ),
        OrbitFiber (m₂ := m₂) (fun l => (letters l).map (eval (fun i => ((node i).val : F))))
          φ.toRingHom encode Core A Rep U r₁ x bound B₁ b₁ α)
    (hB : 1 ≤ B) (hα : 0 ≤ α) (hb₁ : b₁ + α ≤ B) (hk : 0 < k)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter m₂ l ∧ encode t l = q)
    (hrep : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters m₂ d).map (encode t))
    (height : WholeHeight bits U₀ M T r w c out input)
    (hrank : ∀ t (τ : F →+* ℂ), ((c t).map τ).rank ≤ r)
    (hlrank : ∀ v ∈ places, ∀ τ : F →+* ℂ, ∀ t j, j ∈ waveIndices x →
      ((lift v t (u t j)).map τ).rank ≤ unused + 2 * rows * Fintype.card X / n)
    (hn : 0 < n) (hcorrection : (1 - correction).rank * n ≤ 2 * rows * Fintype.card X)

    (entryBound cap err scaleBound coeffMass liftBound : ℝ) (digits width : ℕ)
    (hb : 0 ≤ bound) (hB₁ : 0 ≤ B₁) (hs : 0 ≤ scaleBound)
    (hmass : 0 ≤ coeffMass) (hlb : 0 ≤ liftBound)
    (hwidth : ⌊(Fintype.card A:ℝ)*Fintype.card Rep*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊ ≤ width)
    (hentry : cap + 2 / (2 : ℝ)^digits ≤ entryBound) (hdigits : cap ≤ 2^digits) :
    let shift := fun v t z => waveShear (π v) (raw t z)
    let corr := fun (v : Ideal (𝓞 F)) (_ : Fin (m*s) × Bool) (_ : ℤ) => waveShear (π v) correction
    let op := fun v t z => shift v t z * (corr v t z).map C + (lift v t z).map C
    let poly := fun v t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W F) • op v t (u t j)) + (c t).map C
    let term := fun v => sliceMatrix (poly v) word (out.map C) (input.map C)
    let opBound := coeffMass * (max 1 (size : ℝ)) ^ d + liftBound
    let dim := Fintype.card X
    let δ := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      (((k * (3 * 2^k) : ℕ) : ℝ) * (dim * B)^(k * (3 * 2^k)) * α + 0))
    let R := (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * opBound) +
      (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U₀+2*M+T+1) + 2 / (2 : ℝ)^bits) + δ) +
      scaleBound * (2^M + 2 / (2 : ℝ)^bits) + (2^M + 2 / (2 : ℝ)^bits)
    let coreBound := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      ((Fintype.card Core:ℝ) * B₁)^(k * (3 * 2^k)))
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
        RegisterModel Core Rep H m N s (Fintype.card A) digits width entryBound cap err
          ((algebraMap (𝓞 F) F a • (term v).map (eval (fun i => ((node i).val : F)))).map φ) := by
  exact corrected_word_family (L:=L) (size:=size) (d:=d)
    (liftRank:=unused + 2 * rows * Fintype.card X / n)
    G places letters encode U _ x bound B₁ b₁ α B out input w c digitsOf u π correction raw lift
    hraw fiber hB hα hb₁ hk hu hmem hrep height hrank hlrank hn hcorrection
    (physical_total_rank hn r (waveIndices x).card unused rows (Fintype.card X))
    entryBound cap err scaleBound coeffMass liftBound digits width hb hB₁ hs hmass hlb
    hwidth hentry hdigits
end Q484.General


