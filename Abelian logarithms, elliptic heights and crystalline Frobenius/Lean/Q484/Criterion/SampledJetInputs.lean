import Q484.Criterion.SampledRegisterGrid
import Q484.Local.RegisterJet
namespace Q484.Criterion
open Q484.Division
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping Real
open scoped Classical NumberField
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option linter.unusedVariables false in
set_option maxHeartbeats 8500000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
theorem sampledJetInputs {F I V Drow : Type} [AddCommGroup I] [Nonempty I] [Fintype Drow] [DecidableEq Drow] [Nonempty Drow] {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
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
    (e : (I × Drow) ≃ Fin H × (↥full → Fin m₂ × (Multiplicative S)))
    (key : Fin m₀ ↪ (Fin k → κ))
    (coord : Fin m₀ ↪ ↥full × η)
    (rest : W → (Fin k → κ) → (↥full → (Multiplicative S)) → ℂ × (σ → ℂ))
    (b : W → Fin k → κ → ℂ)
    (Uf Vf : Fin (m₀*s₀) × Bool → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, Uf t * Vf t = 1) (hvu : ∀ t, Vf t * Uf t = 1)
    (rr : ℕ) (B₁ δ₁ : ℝ) (hB₁ : 1 ≤ B₁) (hδ₁ : 0 ≤ δ₁)
    {Ξ : Type} (letter : Ξ → Matrix (I × Drow) (I × Drow) F)
    (encode : Fin (m₀*s₀) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (y : ℝ) {δ B₀ ρ : ℝ} {U M P₀ r T₀ : ℕ}
    (hm₂ : 0 < m₂)
    (hu : ∀ t : Fin (m₀*s₀) × Bool, ∀ u : ℤ, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ → u.natAbs < m₂^k)
    (hε₁ : (Fintype.card (I × Drow) : ℝ)^(k * (3 * 2^k)) * (k * (3 * 2^k) + 1 : ℕ) *
            (B₁ + δ₁)^(k * (3 * 2^k)) * δ₁ ≤ δ)
    (hM : (N : ℝ)^m₀ * Real.exp (((k:ℝ)+6)*m₂*Real.log m₂) ^ Fintype.card (↥full) ≤ 2^M)
    (hsmall : ((waveIndices y).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B₀) ≤ 1 / 2^(P₀+1))
    (hsize : ((waveIndices y).card : ℝ) * (δ + B₀) ≤ 2^T₀)
    (hrank : ∀ t : Fin (m₀*s₀) × Bool,
      H * ((8 * (1/y) * N + 4 * (2 : ℝ)^(waveBit t)) *
          (N : ℝ)^(m₀-1)) +
          (waveIndices y).card * ρ ≤ r)
    (hrd : r ≤ 2^U) (hbits₀ : P₀+U+(2*U+2*M+T₀+1)+4 ≤ bits)
    (hd : Fintype.card (I × Drow) ≤ 2^(U/2)) (hn : m₀*s₀+1 ≤ U)
    (hu₀ : 1024 ≤ U) (hm₀ : U^400 ≤ 2*U+2*M+1) (hp : (2*U+2*M+1)*U^3 ≤ P₀)
    (hx : 0 ≤ y) (hx' : (U:ℝ)^1203 ≤ y^3)
    (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hden : ∀ t l, boundedLetter m₂ l → ∀ i j, IdealClears J (letter (encode t l) i j))
    (hsize₀ : ∀ t l, boundedLetter m₂ l → ∀ τ : F →+* ℂ, ∀ i j, ‖τ (letter (encode t l) i j)‖ ≤ C₀)
    (hB₀ : ((Fintype.card (I × Drow) : ℝ)*C₀+1)^(k * (3 * 2^k)) ≤ B₀)
    (t d : ℕ)
    (localHeight prec : ℝ) (hprec : 0 ≤ prec)
    (permutation : Ideal (𝓞 F) → Equiv.Perm (I × Drow))
    :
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
    (∀ t l, boundedLetter m₂ l → ∃ L E : Matrix (I × Drow) (I × Drow) ℂ,
      (letter (encode t l)).map σ₀.toRingHom = P t l + L + E ∧ L.rank ≤ rr ∧ ∀ i j, ‖E i j‖ ≤ δ₁) →
    ∃ digits : Fin (m₀*s₀) × Bool → ℤ → List Ξ,
      (∀ t u, (digits t u).length ≤ k * (3 * 2^k)) ∧
      (∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m₂ l ∧ encode t l = a) ∧
      (∀ t u, window t u → ∃ d : Fin k → ℤ, digits t u = (digitLetters m₂ d).map (encode t)) ∧
    let Z := fun t u => ((digits t u).map letter).prod
    ∀
    (raw : (Fin (m₀*s₀) × Bool) → ℤ → Matrix (I × Drow) (I × Drow) (MvPolynomial V F))
    (selected : Finset I) (n rawBits rows : ℕ) (hlen : n ^ 2 ≤ selected.card)
    (fw : complexBallApproximation F)
    (Hrow : ℝ) (hh : 0 ≤ Hrow) (hb : ballThreshold F + selected.card * Hrow ≤ rawBits * Real.log 2)
    (finBound : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (good : FinitePlace F → I → Prop) (good' : InfinitePlace F → I → Prop)
    (boundExp Hbudget : ℝ) (hA : 0 ≤ boundExp)
    (hcst : 1 + rows * (((selected.card : ℝ) + 1)^rows * (((selected.card : ℝ) + 1)^rows + 1)) ≤ (2 : ℝ) ^ boundExp)
    (hb' : ∀ w, 0 ≤ finBound w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ r, coefficientCost r finBound aa ≤ Hbudget)
    (original : ∀ v, waveDomain m₀ s₀ y → Matrix (I × Drow) (I × Drow) (receiveField F p place v)) (x : ∀ v, V → receiveField F p place v)
    (m : ℝ) (hm : 0 ≤ m)
    (hR : (2 : ℝ)^m * max 1 ((selected.card.factorial : ℝ)^rows * (2 : ℝ)^rawBits) ≤ (2 : ℝ)^localHeight)
    (m₁ : ℝ) (hm₁ : 0 ≤ m₁) (hbudget₁ : (k * (3 * 2^k) : ℕ) * m₁ ≤ m)
    (hz : ∀ v t l, boundedLetter m₂ l → ∀ i j,
      ‖algebraMap F (receiveField F p place v) (letter (encode t l) i j)‖ ≤ (2 : ℝ)^m₁)
    (jets : RegisterJetInputs m₀ s₀ y (receiveField F p place)
      (fun v => permutation v.val) raw selected rows Hrow finBound aa good good'
      d original x prec m),
    let shift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix (I × Drow) (I × Drow) (MvPolynomial V F) := fun v i z => waveShear (permutation v) (raw i z)
    let logPrime := Real.log p / Real.log 2
    let valBound : ℕ := ⌈localHeight / logPrime⌉₊
    let modOrder : ℕ := 2 * valBound + ⌈40 * prec / logPrime⌉₊ + 1
    let height : ℝ := ((rawBits + Hbudget + Real.log ((selected.card.factorial : ℝ) ^ rows) / Real.log 2 + boundExp) * Real.log 2 + (2 * (valBound : ℝ) * Real.log p + Real.log (max 1
          ((Fintype.card (I × Drow) : ℝ) * (Real.exp (ballThreshold F) * (p : ℝ) ^ modOrder / (p : ℝ) ^ valBound) ^ 2))) +
          Real.log 2)
    ∃ correction : Matrix (I × Drow) (I × Drow) F, (1 - correction).rank * n ≤ 2 * rows * Fintype.card (I × Drow) ∧
    let corr : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix (I × Drow) (I × Drow) F :=
      fun v _ _ => waveShear (permutation v) correction
    let residual := fun (v : ↥(primesOverFinset place (𝓞 F))) (u : waveDomain m₀ s₀ y) =>
      (Z u.1.1 u.1.2).map (algebraMap F (receiveField F p place v)) - original v u +
      ((shift v.val u.1.1 u.1.2).map (MvPolynomial.map (algebraMap F (receiveField F p place v)))).map (eval (x v)) *
        (1 - (corr v.val u.1.1 u.1.2).map (algebraMap F (receiveField F p place v)))
    ∃ lift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix (I × Drow) (I × Drow) F,
      (∀ (v : ↥(primesOverFinset place (𝓞 F))) (u : waveDomain m₀ s₀ y),
        ((lift v.val u.1.1 u.1.2).map (algebraMap F (receiveField F p place v))).rank ≤ (residual v u).rank) ∧
      (∀ (v : ↥(primesOverFinset place (𝓞 F))) (u : waveDomain m₀ s₀ y) i j (τ : F →+* ℂ),
        ‖τ (lift v.val u.1.1 u.1.2 i j)‖ ≤ ((residual v u).rank : ℝ) *
        (Real.exp (ballThreshold F) * (p : ℝ) ^ modOrder / (p : ℝ) ^ valBound) ^ 2) ∧
      RegisterObstruction (H := H) (N := N) (m₀ := m₀) (s₀ := s₀) (L := L)
        p place
        bits U M r T₀ t d B₀ y m prec height (J ^ (k * (3 * 2^k))) Z shift corr lift := by
  intro window A bound v H₀ X e₀ C R q P loss hR₁ hP hw
  obtain ⟨digits,hl,hmem,hrep,tail⟩ :=
    sampledRegisterGrid (V := V) (L := L) (H := H) (m₀ := m₀) (N := N) (s₀ := s₀)
      p place W σ₀ imag himag bits S h hs full idx e key coord rest b Uf Vf huv hvu
      rr B₁ δ₁ hB₁ hδ₁ letter encode y hm₂ hu hε₁ hM hsmall hsize hrank hrd hbits₀
      hd hn hu₀ hm₀ hp hx hx' J hJ C₀ hC₀ hden hsize₀ hB₀ t d localHeight prec hprec
      permutation hR₁ hP hw
  refine ⟨digits,hl,hmem,hrep,?_⟩
  intro Z raw selected n rawBits rows hlen fw Hrow hh hb finBound aa good good'
    boundExp Hbudget hA hcst hb' haa hbudget original x m hm hR m₁ hm₁ hbudget₁ hz jets
  exact tail raw selected jets.hsel n rawBits rows hlen fw Hrow hh hb finBound aa
    jets.hrow jets.block good good' jets.hc jets.hc' jets.reg jets.reg' jets.hdeg
    boundExp Hbudget hA hcst hb' haa hbudget original x m hm hR m₁ hm₁ hbudget₁ hz
    jets.ht0 jets.ho0

end Q484.Criterion
