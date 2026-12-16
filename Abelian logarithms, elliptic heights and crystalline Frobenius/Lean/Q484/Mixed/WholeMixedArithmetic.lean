import Q484.Mixed.WholeTrace
import Q484.Criterion.WholeArithmeticGrid

namespace Q484.Mixed
open Q484.Division
set_option maxRecDepth 5000
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping Real
open scoped Classical
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

open scoped NumberField
set_option linter.unusedVariables false in
set_option maxHeartbeats 8500000 in
theorem whole_mixed_arithmetic_grid {F I V Drow : Type} [AddCommGroup I] [Nonempty I] [Fintype Drow] [DecidableEq Drow] [Nonempty Drow] {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    [NeZero N] {Y Y₀ : Type}
    [Fintype Y] [DecidableEq Y]
    [Fintype Y₀] [DecidableEq Y₀]
    [Nonempty (sliceData H m₀ N s₀)]
    (σ₀ : F →ₐ[ℚ] ℂ) (imag : L) (himag : imag ^ 2 = -1) (bits : ℕ)
    (e : (I × Drow) ≃ Fin H × Y) (f : (Fin m₀ → Fin N) ↪ Y₀)
    (A₀ : Matrix Y Y₀ ℂ) (D : Matrix Y₀ Y ℂ)
    {b : ℝ} (hda : D * A₀ = 1)
    (ha : ∀ i k, ‖A₀ i k‖ ≤ b) (hd' : ∀ i k, ‖D i k‖ ≤ b)
    (y : ℝ) (E : Fin (m₀*s₀) × Bool → ℤ → Matrix (I × Drow) (I × Drow) ℂ)
    (Z : Fin (m₀*s₀) × Bool → ℤ → Matrix (I × Drow) (I × Drow) F)
    {δ B₀ ρ : ℝ} {U M P₀ r T₀ : ℕ}
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ((distinguishedLift e (fullWaveTerm f A₀ D t u) - E t u).rank : ℝ) ≤ ρ)
    (he₀ : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ i j, ‖E t u i j - σ₀ (Z t u i j)‖ ≤ δ)
    (hM : (N : ℝ)^m₀ * b ≤ 2^M)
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
    (hden₀ : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ i j, IdealClears J (Z t u i j))
    (hB : 0 ≤ B₀) (hall : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ (τ : F →+* ℂ) i j, ‖τ (Z t u i j)‖ ≤ B₀)
    (t d : ℕ)
    (localHeight prec : ℝ) (hprec : 0 ≤ prec)
    (permutation : Ideal (𝓞 F) → Equiv.Perm (I × Drow))
    (raw : (Fin (m₀*s₀) × Bool) → ℤ → Matrix (I × Drow) (I × Drow) (MvPolynomial V F))
    (selected : Finset I) (hsel : selected.Nonempty) (n rawBits rows : ℕ) (hlen : n ^ 2 ≤ selected.card)
    (fw : complexBallApproximation F)
    (Hrow : ℝ) (hh : 0 ≤ Hrow) (hb : ballThreshold F + selected.card * Hrow ≤ rawBits * Real.log 2)
    (finBound : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u : waveDomain m₀ s₀ y, ∃ k r d,
      (raw u.1.1 u.1.2 (i,k) (i,r)).coeff d = z) Hrow)
    (block : ∀ q z (i j : I × Drow), i.1 ≠ j.1 → raw q z i j = 0)
    (good : FinitePlace F → I → Prop) (good' : InfinitePlace F → I → Prop)
    (hc : ∀ l x, (selected.filter fun y => ¬ good l (x+y)).card ≤ rows)
    (hc' : ∀ l x, (selected.filter fun y => ¬ good' l (x+y)).card ≤ rows)
    (reg : ∀ (l : FinitePlace F) (u : waveDomain m₀ s₀ y) d i, good l i → ∀ k r,
      l ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ finBound l)
    (reg' : ∀ (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) d i, good' l i → ∀ k r,
      ‖l.embedding ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ aa l)
 (hdeg : ∀ (u : waveDomain m₀ s₀ y) i j, (raw u.1.1 u.1.2 i j).totalDegree ≤ d)
    (boundExp Hbudget : ℝ) (hA : 0 ≤ boundExp)
    (hcst : 1 + rows * (((selected.card : ℝ) + 1)^rows * (((selected.card : ℝ) + 1)^rows + 1)) ≤ (2 : ℝ) ^ boundExp)
    (hb' : ∀ w, 0 ≤ finBound w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ r, coefficientCost r finBound aa ≤ Hbudget)
    (original : ∀ v, waveDomain m₀ s₀ y → Matrix (I × Drow) (I × Drow) (receiveField F p place v)) (x : ∀ v, V → receiveField F p place v)
    (m : ℝ) (hm : 0 ≤ m)
    (hR : (2 : ℝ)^m * max 1 ((selected.card.factorial : ℝ)^rows * (2 : ℝ)^rawBits) ≤ (2 : ℝ)^localHeight)
    (hz0 : ∀ v (u : waveDomain m₀ s₀ y) i j, ‖(algebraMap F (receiveField F p place v)) (Z u.1.1 u.1.2 i j)‖ ≤ ((2 : ℝ)^m))
    (ht0 : ∀ v (u : waveDomain m₀ s₀ y) i j, ‖(original v u - ((waveShear (permutation v.val) (raw u.1.1 u.1.2)).map (MvPolynomial.map (algebraMap F (receiveField F p place v)))).map (eval (x v))) i j‖ ≤ (2 : ℝ) ^ (-40 * prec))
    [Nonempty V] {P : Type} [Field P] [CharZero P] {k : ℕ}
    (period : ℂ) (periods : Matrix V V ℂ) (anchor : V → ℤ)
    (test : MvPolynomial V ℚ) (point : V → P)
    (Φ : PowerSpace V k →L[ℂ] ℂ) (S : Set ((Fin k → Letter V) → ℤ))
    (primes : Finset ℕ) (aux exponent : ℕ)
    (hzero : aeval point test = 0) (hanchor : aeval (fun i => (anchor i : ℂ)) test ≠ 0)
    (hnodes : t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1 ≤ sampledIndex S primes aux ^ exponent)
    (hexclude : ∀ (n : ℕ) (nodes : Fin n → V → ℂ) (weight : Option (Fin n) → ℂ),
      (∀ i, ‖nodes i‖ ≤ (sampledIndex S primes aux : ℝ)^exponent) →
      (∀ i, ‖weight i‖ ≤ (sampledIndex S primes aux : ℝ)^exponent) →
      ¬ Nonempty (TraceData (aeval point test) (equationSpace ℂ S) Φ weight
        (fun i => aeval (Option.elim i (fun l => (anchor l : ℂ)) nodes) test)
        (fun i => sample k period periods (Option.elim i (fun l => (anchor l : ℂ)) nodes)) none
        ((2:ℝ)^((sampledIndex S primes aux)^4))⁻¹))
    (ho0 : ∀ v (u : waveDomain m₀ s₀ y) i j, ‖original v u i j‖ ≤ (2 : ℝ)^m)
    :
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
      WholeReceivingObstruction (H := H) (N := N) (m₀ := m₀) (s₀ := s₀) (L := L)
        p place
        bits U M r T₀ t d B₀ y m prec height J Z shift corr lift := by
  have data := wholeReceivingActual (L := L) period periods anchor test point hzero Φ S primes aux exponent p place σ₀ imag himag bits e f A₀ D hda ha hd' y E Z
    hE he₀ hM hsmall hsize hrank hrd hbits₀ hd hn hu₀ hm₀ hp hx hx' J hJ hden₀ hB hall
    t d localHeight prec hprec permutation raw selected hsel n rawBits rows hlen fw
    Hrow hh hb finBound aa hrow block good good' hc hc' reg reg' hdeg boundExp Hbudget
    hA hcst hb' haa hbudget original x m hm hR hz0 ht0 ho0
  obtain ⟨correction,hcorr,lift,hrank',hnorm,hphysical⟩ := data
  refine ⟨correction,hcorr,lift,hrank',hnorm,?_⟩
  exact whole_trace_obstruction (H := H) (N := N) (m₀ := m₀) (s₀ := s₀) (L := L) p place bits U M r T₀ t d B₀ y m prec _ J Z _ _ lift period periods anchor test point Φ S primes aux exponent hanchor hnodes hexclude hphysical

end Q484.Mixed



