import Q484.Criterion.WholeReceivingObstruction
import Q484.Main.PhysicalWordGoal
import Q484.Criterion.RegisterObstruction
import Q484.Criterion.WholeReceivingGoal
import Q484.Division.ReceiveFW

namespace Q484.Criterion
open Q484.Division
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping Real
open scoped Classical NumberField
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxRecDepth 12000
set_option maxHeartbeats 8500000 in
theorem physicalWordObstruction {F I V : Type} {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (fw : complexBallApproximation F)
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
    (x : ∀ v, V → receiveField F p place v) (m prec height mass : ℝ) (hm : 0 ≤ m) (hprec : 0 ≤ prec)
    (henv : jointEnvelope (K := F) (fun z => ∃ v : ↥(primesOverFinset place (𝓞 F)), ∃ L : List Ξ,
      L.length ≤ power * (3 * 2^power) ∧
      ∃ i j b, ((L.map (letters v.val)).prod i j).coeff b = z) height)
    (hfamily : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ L : List Ξ, L.length ≤ power * (3 * 2^power) → ∀ i j,
      let f := (L.map (letters v)).prod i j
      f.totalDegree ≤ d ∧ ∀ τ : F →ₐ[ℚ] ℂ, ∑ b ∈ f.support, ‖τ (f.coeff b)‖ ≤ mass)
    (hlocal : ∀ v t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ → ∀ i j,
      localPair ((2 : ℝ)^m) ((2 : ℝ)^(-40*prec)) (algebraMap F (receiveField F p place v) (Z t z i j))
        (eval (x v) (MvPolynomial.map (algebraMap F (receiveField F p place v))
          (((digits t z).map (letters v.val)).prod i j)))) :
    Q484.Upper.PhysicalModel (primesOverFinset place (𝓞 F)) letters power d mass ∧
    RegisterObstruction (H := H) (N := N) (m₀ := m₀) (s₀ := s₀) (L := L) p place
      bits U M r T₀ t d B₀ y m prec height J Z
      (fun v t z => ((digits t z).map (letters v)).prod)
      (fun _ _ _ => 1) (fun _ _ _ => 0) := by
  obtain ⟨models,goal⟩ := physicalWordGoal (L := L) 0 0 0 0 (0 : V → ℚ)
    (by simp) (scalarProbe V) ∅ ∅ (t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1) 1
    p place (NeZero.ne place) (primesOverFinset place (𝓞 F)) (Q484.Upper.nodeRing F)
    (receiveField F p place) (receive_dense F p place) (receive_ultra F p place)
    (receive_hr F p place) σ₀ imag himag bits e f A₀ D hda ha hd' y E Z
    hE he₀ hM hsmall hsize hrank hrd hbits₀ hd hn hu₀ hm₀ hp hx hx' J hJ hden₀ hB hall
    t d letters digits power hlen x m prec height mass hm hprec henv hfamily hlocal
  refine ⟨models,?_⟩
  apply registerObstruction
  apply wholeReceivingObstruction
  apply wholeActualStationGoal_receiving
  · exact fw
  apply wholeStationGoal_actual
  apply wholeLabelledGoal_station
  apply wholePhysicalGoal_labelled
  exact goal

end Q484.Criterion
