import Q484.Criterion.WholeSharedPhysicalJet
import Q484.Upper.PhysicalModel
import Q484.Local.GreedyWave
import Q484.Tensor.SharedJoint

namespace Q484.Criterion
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping Real
open scoped Classical
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxRecDepth 10000
private theorem wordMapIdentity {I F K : Type} [Fintype I] [DecidableEq I] [Field F] [CommRing K]
    (f : F →+* K) : (1 : Matrix I I F).map f = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

private theorem wordMapZero {I F K : Type} [CommRing F] [CommRing K]
    (f : F →+* K) : (0 : Matrix I I F).map f = 0 := by
  ext i j
  simp

set_option maxHeartbeats 8500000 in
theorem physicalWordGoal {P : Type} [Field P] [CharZero P] {F I V : Type} {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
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

    [NeZero N] {Y Y₀ : Type}
    [Fintype Y] [DecidableEq Y]
    [Fintype Y₀] [DecidableEq Y₀]
    [Nonempty (sliceData H m₀ N s₀)]
    (σ₀ : F →ₐ[ℚ] ℂ) (imag : L) (himag : imag ^ 2 = -1) (bits : ℕ)
    (e : I ≃ Fin H × Y) (f : (Fin m₀ → Fin N) ↪ Y₀)
    (A₀ : Matrix Y Y₀ ℂ) (D : Matrix Y₀ Y ℂ)
    {b : ℝ} (hda : D * A₀ = 1)
    (ha : ∀ i k, ‖A₀ i k‖ ≤ b) (hd' : ∀ i k, ‖D i k‖ ≤ b)
    (y : ℝ) (E : Fin (m₀*s₀) × Bool → ℤ → Matrix I I ℂ)
    (Z : Fin (m₀*s₀) × Bool → ℤ → Matrix I I F)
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
    (hd : Fintype.card I ≤ 2^(U/2)) (hn : m₀*s₀+1 ≤ U)
    (hu₀ : 1024 ≤ U) (hm₀ : U^400 ≤ 2*U+2*M+1) (hp : (2*U+2*M+1)*U^3 ≤ P₀)
    (hx : 0 ≤ y) (hx' : (U:ℝ)^1203 ≤ y^3)
    (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥)
    (hden₀ : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ i j, IdealClears J (Z t u i j))
    (hB : 0 ≤ B₀) (hall : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ (τ : F →+* ℂ) i j, ‖τ (Z t u i j)‖ ≤ B₀)
    (t d : ℕ)
    {Ξ : Type} (letters : Ideal (𝓞 F) → Ξ → Matrix I I (MvPolynomial V F))
    (digits : Fin (m₀*s₀) × Bool → ℤ → List Ξ) (power : ℕ)
    (hlen : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      (digits t z).length ≤ power * (3 * 2^power))
    (x : ∀ v, V → K v) (m prec height mass : ℝ) (hm : 0 ≤ m) (hprec : 0 ≤ prec)
    (henv : jointEnvelope (K := F) (fun z => ∃ v : ↥s, ∃ L : List Ξ,
      L.length ≤ power * (3 * 2^power) ∧
      ∃ i j b, ((L.map (letters v.val)).prod i j).coeff b = z) height)
    (hfamily : ∀ v ∈ s, ∀ L : List Ξ, L.length ≤ power * (3 * 2^power) → ∀ i j,
      let f := (L.map (letters v)).prod i j
      f.totalDegree ≤ d ∧ ∀ τ : F →ₐ[ℚ] ℂ, ∑ b ∈ f.support, ‖τ (f.coeff b)‖ ≤ mass)
    (hlocal : ∀ v t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ → ∀ i j,
      localPair ((2 : ℝ)^m) ((2 : ℝ)^(-40*prec)) (algebraMap F (K v) (Z t z i j))
        (eval (x v) (MvPolynomial.map (algebraMap F (K v))
          (((digits t z).map (letters v.val)).prod i j)))) :
    Q484.Upper.PhysicalModel s letters power d mass ∧
    WholePhysicalGoal (H := H) (N := N) (m₀ := m₀) (s₀ := s₀) (L := L)
      period periods anchor test point Φ S primes aux exponent p place s R K
      bits U M r T₀ t d B₀ y m prec height J Z
      (fun v t z => ((digits t z).map (letters v)).prod)
      (fun _ _ _ => 1) (fun _ _ _ => 0) := by
  refine ⟨Q484.Upper.physicalModel s letters power d mass hfamily, ?_⟩
  let words := fun v t z => ((digits t z).map (letters v)).prod
  unfold WholePhysicalGoal
  intro grid
  obtain ⟨u,w,c₀,out,input,G,hG,hlog,hcR,hu,hw,hc,ho,hi,hAllPlaces,h⟩ :=
    wholePhysicalJet (L := L) period periods anchor test point hzero Φ S primes aux exponent
      p place hplace s R K (fun v => algebraMap F (K v)) hσ ultra hr σ₀ imag himag bits
      e f A₀ D hda ha hd' y E Z hE he₀ hM hsmall hsize hrank hrd hbits₀ hd hn
      hu₀ hm₀ hp hx hx' J hJ hden₀ hB hall t d words (fun _ _ _ => 1) (fun _ _ _ => 0)
  refine ⟨u,w,c₀,out,input,G,hG,hlog,hcR,hu,hw,hc,ho,hi,hAllPlaces,?_⟩
  intro B ε ops op poly endpoint term nodes A target Node T
    hm_bits cover q ht hs hne loc hunit hnorm gain small budget htpos
  refine h x m prec hm hprec hm_bits ?_ ?_ cover q ht hs hne loc hunit hnorm
    gain small budget htpos height ?_
  · intro v t z hz i j
    simpa only [wordMapIdentity, wordMapZero, Matrix.mul_one, add_zero, Matrix.map_apply]
      using hlocal v t z hz i j
  · intro v t z hz i j
    refine le_trans ?_ (hfamily v.val v.property _ (hlen t z hz) i j).1
    unfold MvPolynomial.totalDegree
    exact Finset.sup_mono (MvPolynomial.support_map_subset ..)
  · have incl (z : F) (hz : ∃ v : ↥s, ∃ a : waveDomain m₀ s₀ y, ∃ i j b,
        (op v.val a.1.1 a.1.2 i j).coeff b = z) :
        ∃ v : ↥s, ∃ L : List Ξ, L.length ≤ power * (3 * 2^power) ∧
          ∃ i j b, ((L.map (letters v.val)).prod i j).coeff b = z := by
      obtain ⟨v,a,i,j,b,rfl⟩ := hz
      refine ⟨v,_,hlen _ _ a.property,i,j,b,?_⟩
      simp only [op, wordMapIdentity, wordMapZero, Matrix.mul_one, add_zero]
    obtain ⟨f,a,hf,ha,h₁,h₂,hc⟩ := henv
    exact ⟨f,a,hf,ha,fun v z h => h₁ v z (incl z h),fun v z h => h₂ v z (incl z h),hc⟩

end Q484.Criterion
