import Q484.Criterion.SharedPhysicalJet
import Q484.Local.GreedyWave
import Q484.Tensor.SharedJoint

namespace Q484.Criterion
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping Real
open scoped Classical
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option linter.unusedVariables false in
set_option maxHeartbeats 8500000 in
theorem gridPhysicalJet {P : Type} [Field P] [CharZero P] {F I V : Type} {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {k : ℕ} (period : ℂ) (periods : Matrix V V ℂ) (anchor : V → ℤ)
    (test : MvPolynomial V ℚ) (point : V → P) (hzero : aeval point test = 0)
    (Φ : PowerSpace V k →L[ℂ] ℂ) (S : Set ((Fin k → Letter V) → ℤ))
    (primes : Finset ℕ) (aux exponent : ℕ)
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (hplace : place ≠ ⊥)
    (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)] [∀ v, IsUltrametricDist (K v)]
    [∀ v, Algebra F (K v)] [∀ v, NormedAlgebra ℚ_[p] (K v)]
    (hσ : ∀ v, DenseRange (algebraMap F (K v)))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖algebraMap F (K v) a‖ ≤ 1 → a ∈ R v.val)

    [NeZero N] {Y Y₀ : Fin m₀ → Type}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    [∀ j, Fintype (Y₀ j)] [∀ j, DecidableEq (Y₀ j)]
    [Nonempty (sliceData H m₀ N s₀)]
    (σ₀ : F →ₐ[ℚ] ℂ) (imag : L) (himag : imag ^ 2 = -1) (bits : ℕ)
    (e : I ≃ Fin H × (∀ j, Y j)) (f : ∀ j, Fin N ↪ Y₀ j)
    (A₀ : ∀ j, Matrix (Y j) (Y₀ j) ℂ) (D : ∀ j, Matrix (Y₀ j) (Y j) ℂ)
    {b : Fin m₀ → ℝ}
    (hda : ∀ j, D j * A₀ j = 1) (had : ∀ j, A₀ j * D j = 1)
    (ha : ∀ j i k, ‖A₀ j i k‖ ≤ b j) (hd' : ∀ j i k, ‖D j i k‖ ≤ b j)
    (y : ℝ) (E : Fin (m₀*s₀) × Bool → ℤ → Matrix I I ℂ)
    (Z : Fin (m₀*s₀) × Bool → ℤ → Matrix I I F)
    {δ B₀ ρ : ℝ} {U M P₀ r T₀ : ℕ}
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ((distinguishedLift e (piMatrix (waveTerm f A₀ D t u)) - E t u).rank : ℝ) ≤ ρ)
    (he₀ : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ i j, ‖E t u i j - σ₀ (Z t u i j)‖ ≤ δ)
    (hM : (∏ j, ((N : ℝ) * b j)) ≤ 2^M)
    (hsmall : ((waveIndices y).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B₀) ≤ 1 / 2^(P₀+1))
    (hsize : ((waveIndices y).card : ℝ) * (δ + B₀) ≤ 2^T₀)
    (hrank : ∀ t : Fin (m₀*s₀) × Bool,
      H * ((8 * (1/y) * N + 4 * (2 : ℝ)^(waveBit t)) *
          ∏ k ∈ Finset.univ.erase (gridActive t), (Fintype.card (Y k) : ℝ)) +
          (waveIndices y).card * ρ ≤ r)
    (hrd : r ≤ 2^U) (hbits₀ : P₀+U+(2*U+2*M+T₀+1)+4 ≤ bits)
    (hd : Fintype.card I ≤ 2^(U/2)) (hn : m₀*s₀+1 ≤ U)
    (hu₀ : 1024 ≤ U) (hm₀ : U^400 ≤ 2*U+2*M+1) (hp : (2*U+2*M+1)*U^3 ≤ P₀)
    (hx : 0 ≤ y) (hx' : (U:ℝ)^1203 ≤ y^3)
    (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥)
    (hden₀ : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ i j, IdealClears J (Z t u i j))
    (hB : 0 ≤ B₀) (hall : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ (τ : F →+* ℂ) i j, ‖τ (Z t u i j)‖ ≤ B₀)
    (t d : ℕ)
    (localHeight prec : ℝ) (hprec : 0 ≤ prec)
    (permutation : Ideal (𝓞 F) → Equiv.Perm I)
    (raw : (Fin (m₀*s₀) × Bool) → ℤ → Matrix I I (MvPolynomial V F))
    (block rawBits rows : ℕ)
    (boundExp Hbudget : ℝ)
    (original : ∀ v, waveDomain m₀ s₀ y → Matrix I I (K v)) (x : ∀ v, V → K v)
    (m : ℝ) (hm : 0 ≤ m) (cost : Matrix I I F → Prop)
    (hg : gridWaveConclusion y s K p localHeight prec Z permutation block rawBits rows d
      boundExp Hbudget original x m cost raw)
    (hz0 : ∀ v (u : waveDomain m₀ s₀ y) i j, ‖(algebraMap F (K v)) (Z u.1.1 u.1.2 i j)‖ ≤ ((2 : ℝ)^m))
    (ht0 : ∀ v (u : waveDomain m₀ s₀ y) i j, ‖(original v u - ((waveShear (permutation v.val) (raw u.1.1 u.1.2)).map (MvPolynomial.map (algebraMap F (K v)))).map (eval (x v))) i j‖ ≤ (2 : ℝ) ^ (-40 * prec))
    (ho0 : ∀ v (u : waveDomain m₀ s₀ y) i j, ‖original v u i j‖ ≤ (2 : ℝ)^m)
    :
    let shift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I (MvPolynomial V F) := fun v i z => waveShear (permutation v) (raw i z)
    let logPrime := Real.log p / Real.log 2
    let valBound : ℕ := ⌈localHeight / logPrime⌉₊
    let modOrder : ℕ := 2 * valBound + ⌈40 * prec / logPrime⌉₊ + 1
    let height : ℝ := ((rawBits + Hbudget + Real.log ((block.factorial : ℝ) ^ rows) / Real.log 2 + boundExp) * Real.log 2 + (2 * (valBound : ℝ) * Real.log p + Real.log (max 1
          ((Fintype.card I : ℝ) * (Real.exp (ballThreshold F) * (p : ℝ) ^ modOrder / (p : ℝ) ^ valBound) ^ 2))) +
          Real.log 2)
    ∃ correction : Matrix I I F, cost correction ∧
    let corr : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I F :=
      fun v _ _ => waveShear (permutation v) correction
    let residual := fun (v : ↥s) (u : waveDomain m₀ s₀ y) =>
      (Z u.1.1 u.1.2).map (algebraMap F (K v)) - original v u +
      ((shift v.val u.1.1 u.1.2).map (MvPolynomial.map (algebraMap F (K v)))).map (eval (x v)) *
        (1 - (corr v.val u.1.1 u.1.2).map (algebraMap F (K v)))
    ∃ lift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I F,
      (∀ (v : ↥s) (u : waveDomain m₀ s₀ y),
        ((lift v.val u.1.1 u.1.2).map (algebraMap F (K v))).rank ≤ (residual v u).rank) ∧
      (∀ (v : ↥s) (u : waveDomain m₀ s₀ y) i j (τ : F →+* ℂ),
        ‖τ (lift v.val u.1.1 u.1.2 i j)‖ ≤ ((residual v u).rank : ℝ) *
        (Real.exp (ballThreshold F) * (p : ℝ) ^ modOrder / (p : ℝ) ^ valBound) ^ 2) ∧
      PhysicalGoal (H := H) (N := N) (m₀ := m₀) (s₀ := s₀) (L := L)
        period periods anchor test point Φ S primes aux exponent p place s R K
        bits U M r T₀ t d B₀ y m prec height J Z shift corr lift := by
  intro shift logPrime valBound modOrder height
  unfold gridWaveConclusion at hg
  obtain ⟨correction,hcost,rest⟩ := hg hz0 ht0 ho0
  refine ⟨correction,hcost,?_⟩
  intro corr residual
  obtain ⟨lift,_,hshift,hdeg,_,_,_,_,_,_,harch,hrankLift,_,hcoeff,_⟩ := rest
  refine ⟨lift,hrankLift,harch,?_⟩
  unfold PhysicalGoal
  intro grid
  obtain ⟨u,w,c₀,out,input,G,hG,hlog,hcR,hu,hw,hc,ho,hi,h⟩ :=
    physicalJet (L := L) period periods anchor test point hzero Φ S primes aux exponent
      p place hplace s R K (fun v => algebraMap F (K v)) hσ ultra hr σ₀ imag himag bits
      e f A₀ D hda had ha hd' y E Z hE he₀ hM hsmall hsize hrank hrd hbits₀ hd hn
      hu₀ hm₀ hp hx hx' J hJ hden₀ hB hall t d shift corr lift
  refine ⟨u,w,c₀,out,input,G,hG,hlog,hcR,hu,hw,hc,ho,hi,?_⟩
  intro B ε ops op poly endpoint term nodes A target Node T
    hm_bits cover q ht hs hne loc hunit hnorm gain small budget htpos
  exact h x m prec hm hprec hm_bits hshift hdeg cover q ht hs hne loc hunit hnorm
    gain small budget htpos height hcoeff

end Q484.Criterion

