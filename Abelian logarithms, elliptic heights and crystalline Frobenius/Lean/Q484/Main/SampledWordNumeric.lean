import Q484.Main.PhysicalWordNumeric
import Q484.Smooth.SampledPhysicalFamily
import Q484.Criterion.EncodedDen
namespace Q484.Criterion
open Q484.Division
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping Real
open scoped Classical NumberField
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option linter.unusedVariables false in
set_option maxHeartbeats 8500000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
theorem sampledWordNumeric {F I V : Type} {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    [NeZero N] {k m₂ J₂ : ℕ} {σ η κ : Type}
    [Fintype κ] [DecidableEq κ] (W : Type) [Fintype W] [DecidableEq W]
    [Fintype σ] [DecidableEq σ] [Fintype η] [DecidableEq η]
    [Nonempty (sliceData H m₀ N s₀)]
    (σ₀ : F →ₐ[ℚ] ℂ) (imag : L) (himag : imag ^ 2 = -1) (bits : ℕ)
    (S : AddSubgroup (η → ZMod N)) [Fintype S] (h : η → ℂ) (hs : sampledBounds h m₂ k N S)
    (full : Finset σ) (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J₂)) ≃ Fin H)
    (e : I ≃ Fin H × (↥full → Fin m₂ × (Multiplicative S)))
    (key : Fin m₀ ↪ (Fin k → κ))
    (coord : Fin m₀ ↪ ↥full × η)
    (rest : W → (Fin k → κ) → (↥full → (Multiplicative S)) → ℂ × (σ → ℂ))
    (b : W → Fin k → κ → ℂ)
    (Uf Vf : Fin (m₀*s₀) × Bool → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, Uf t * Vf t = 1) (hvu : ∀ t, Vf t * Uf t = 1)
    (rr : ℕ) (B₁ δ₁ : ℝ) (hB₁ : 1 ≤ B₁) (hδ₁ : 0 ≤ δ₁)
    {Ξ : Type} (letter : Ξ → Matrix I I F)
    (encode : Fin (m₀*s₀) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (y : ℝ) {δ B₀ ρ : ℝ} {U M P₀ r T₀ : ℕ}
    (hm₂ : 0 < m₂)
    (hu : ∀ t : Fin (m₀*s₀) × Bool, ∀ u : ℤ, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ → u.natAbs < m₂^k)
    (hε₁ : (Fintype.card I : ℝ)^(k * (3 * 2^k)) * (k * (3 * 2^k) + 1 : ℕ) *
            (B₁ + δ₁)^(k * (3 * 2^k)) * δ₁ ≤ δ)
    (hM : (N : ℝ)^m₀ * Real.exp (((k:ℝ)+6)*m₂*Real.log m₂) ^ Fintype.card (↥full) ≤ 2^M)
    (hsmall : ((waveIndices y).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B₀) ≤ 1 / 2^(P₀+1))
    (hsize : ((waveIndices y).card : ℝ) * (δ + B₀) ≤ 2^T₀)
    (hrank : ∀ t : Fin (m₀*s₀) × Bool,
      H * ((8 * (1/y) * N + 4 * (2 : ℝ)^(waveBit t)) *
          (N : ℝ)^(m₀-1)) +
          (waveIndices y).card * ρ ≤ r)
    (hrd : r ≤ 2^U) (hbits₀ : P₀+U+(2*U+2*M+T₀+1)+4 ≤ bits)
    (hd : Fintype.card I ≤ 2^(U/2)) (hn : m₀*s₀+1 ≤ U)
    (hu₀ : 1024 ≤ U) (hm₀ : U^400 ≤ 2*U+2*M+1) (hp : (2*U+2*M+1)*U^3 ≤ P₀)
    (hx : 0 ≤ y) (hx' : (U:ℝ)^1203 ≤ y^3)
    (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hden : ∀ t l, boundedLetter m₂ l → ∀ i j, IdealClears J (letter (encode t l) i j))
    (hsize₀ : ∀ t l, boundedLetter m₂ l → ∀ τ : F →+* ℂ, ∀ i j, ‖τ (letter (encode t l) i j)‖ ≤ C₀)
    (hB₀ : ((Fintype.card I : ℝ)*C₀+1)^(k * (3 * 2^k)) ≤ B₀)
    (t d : ℕ)
    (fw : complexBallApproximation F)
    (letters : Ideal (𝓞 F) → Ξ → Matrix I I (MvPolynomial V F))
    (x : ∀ v, V → receiveField F p place v) (m prec height coeffMass : ℝ) (hm : 0 ≤ m) (hprec : 0 ≤ prec)
    (henv : jointEnvelope (K := F) (fun z => ∃ v : ↥(primesOverFinset place (𝓞 F)), ∃ L : List Ξ,
      L.length ≤ k * (3 * 2^k) ∧
      ∃ i j b, ((L.map (letters v.val)).prod i j).coeff b = z) height)
    (hfamily : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ L : List Ξ, L.length ≤ k * (3 * 2^k) → ∀ i j,
      let f := (L.map (letters v)).prod i j
      f.totalDegree ≤ d ∧ ∀ τ : F →ₐ[ℚ] ℂ, ∑ b ∈ f.support, ‖τ (f.coeff b)‖ ≤ coeffMass)
    (hmass : 0 ≤ coeffMass)
    (hlocal : ∀ v t (L : List Ξ), L.length ≤ k * (3 * 2^k) →
      (∀ a ∈ L, ∃ l, boundedLetter m₂ l ∧ encode t l = a) → ∀ i j,
      localPair ((2 : ℝ)^m) ((2 : ℝ)^(-40*prec))
        (algebraMap F (receiveField F p place v) ((L.map letter).prod i j))
        (eval (x v) (MvPolynomial.map (algebraMap F (receiveField F p place v))
          ((L.map (letters v.val)).prod i j)))) :
    let window := fun (t : Fin (m₀*s₀) × Bool) (u : ℤ) => |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊
    let A := jointMatrix (fun _ : ↥full => sampleForward (latticePair S) (latticeNode h) m₂)
    let bound := Real.exp (((k:ℝ)+6)*m₂*Real.log m₂) ^ Fintype.card (↥full)
    let v := fun (rr : ↥full) (g : Multiplicative S) (p : Fin m₀) =>
      if (coord p).1 = rr then g.toAdd.val (coord p).2 else 0
    let H₀ := fun (rr : ↥full) (p : Fin m₀) => if (coord p).1 = rr then h (coord p).2 else 0
    let X := (RetainedBox full m₂ J₂ × (↥full → (Multiplicative S))) × W
    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m₂ J₂ (Multiplicative S)) W) idx
    let C := fun t => passiveTransport e e₀ (Uf t)
    let R := fun t => passiveTransport e₀ e (Vf t)
    let q := fun t : Fin (m₀*s₀) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ rest) b (key (gridActive t))
    let P := fun t l => C t * selectionAlphabet N Finset.univ (q t) (spectatorAction W (labelAction full m₂ J₂)) l * R t
    let loss := fun u : ℤ =>
          H * (Fintype.card (Fin m₀ → Fin N) * u.natAbs +
            (Fintype.card (↥full → Fin m₂ × (Multiplicative S)) - Fintype.card (Fin m₀ → Fin N)) * N) +
          k * (Fintype.card (X × (Fin k → Fin N)) * (2^k * (k*m₂))) +
            k * (3 * 2^k) * rr * N
    (∀ t u, window t u → (loss u : ℝ) ≤ ρ * N) →
    (∀ t l, boundedLetter m₂ l → ∀ i j, ‖P t l i j‖ ≤ B₁) →
    (∀ t l, boundedLetter m₂ l → ∃ L E : Matrix I I ℂ,
      (letter (encode t l)).map σ₀.toRingHom = P t l + L + E ∧ L.rank ≤ rr ∧ ∀ i j, ‖E i j‖ ≤ δ₁) →
    ∃ digits : Fin (m₀*s₀) × Bool → ℤ → List Ξ,
      (∀ t u, (digits t u).length ≤ k * (3 * 2^k)) ∧
      (∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m₂ l ∧ encode t l = a) ∧
      (∀ t u, window t u → ∃ d : Fin k → ℤ, digits t u = (digitLetters m₂ d).map (encode t)) ∧
    PhysicalWordConflict (H := H) (m₀ := m₀) (s₀ := s₀) (N := N) (L := L)
      p place bits U M r T₀ t d B₀ y m prec height coeffMass (J ^ (k * (3 * 2^k)))
        letters digits k := by
  intro window A bound v H₀ X e₀ C R q P loss hR₁ hP hw
  obtain ⟨D,hda,_,ha,hd₁,digits,E,hE,he₀,hl,hmem,hrep⟩ :=
    sampledPhysicalFamily W S h hs full idx e key coord rest b Uf Vf huv hvu
      σ₀.toRingHom rr B₁ δ₁ hB₁ hδ₁ letter encode window ρ δ hm₂ hu hε₁ hR₁ hP hw
  refine ⟨digits,hl,hmem,hrep,?_⟩
  obtain ⟨hden₀,hall⟩ := encodedDen J C₀ hC₀ letter encode digits hl hmem hden hsize₀
  have hB : 0 ≤ B₀ := le_trans (by positivity) hB₀
  exact physicalWordNumeric (L := L) p place fw σ₀ imag himag bits e (jointFrequency coord)
    A D hda ha hd₁ y E (fun t u => ((digits t u).map letter).prod)
    hE he₀ hM hsmall hsize hrank hrd hbits₀ hd hn hu₀ hm₀ hp hx hx' _ (pow_ne_zero _ hJ)
    (fun t u _ => hden₀ t u) hB (fun t u _ τ i j => (hall t u τ i j).trans hB₀)
    t d letters digits k (fun t u _ => hl t u) x m prec height coeffMass hm hprec henv hfamily hmass
    (fun v t z _ => hlocal v t _ (hl t z) (hmem t z))

end Q484.Criterion
