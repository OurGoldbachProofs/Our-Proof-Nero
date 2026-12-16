import Q484.Upper.StreamOrbit
import Q484.Tensor.PackedPaper
namespace Q484.Upper
open Q484.Main Q484.Stopping Q484.Quant Q484.Spectral Q484.Readout Q484.Criterion
open Q484.Scales Q484.Smooth Real NumberField Finset
open scoped NumberField Classical

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

open Q484.Tensor Q484.Compression
theorem assembleLetters {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]
    {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ) (pool : Finset ℕ)
    [∀ l : ↥pool, Fact l.val.Prime] {modulus aux : ℕ} [NeZero modulus]
    (haux : aux ∣ modulus) (hdv : ∀ l : ↥pool, l.val ∣ modulus)
    (eqns : Set (κ → ℤ))
    (comp : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (comp l))
    (act : (K ≃ₐ[F] K) →* CoordinateAut κ modulus) (r y : ℕ)
    (z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns)
    (τ : K →ₐ[ℚ] ℂ) (i : F) (hi : τ (algebraMap F K i) = Complex.I)
    (fw : Q484.Local.complexBallApproximation K)
    (hr : 0 < r) (hy : 0 < y) (hpool : ∀ l ∈ pool, y ≤ l)
    {d U m D bits : ℕ} {a W W₁ : ℝ}
    (window : PhysicalWindow U m D a W W₁)
    {H₁ m₁ N₁ s₁ : ℕ} [NeZero N₁] {Y₁ F₁ : Type}
    {X : Type} [Fintype X] [DecidableEq X]
    [Fintype Y₁] [DecidableEq Y₁] [Fintype F₁] [DecidableEq F₁]
    [Nonempty (sliceData H₁ m₁ N₁ s₁)]
    (e₁ : X ≃ Fin H₁ × Y₁) (f : (Fin m₁ → Fin N₁) ↪ F₁)
    (A₁ : Matrix Y₁ F₁ ℂ) (D₁ : Matrix F₁ Y₁ ℂ)
    {b : ℝ}
    (hda : D₁ * A₁ = 1)
    (ha₁ : ∀ i k, ‖A₁ i k‖ ≤ b) (hd₁' : ∀ i k, ‖D₁ i k‖ ≤ b)
    (x : ℝ) {Ξ : Type} (Z : Ξ → Matrix X X K)
    {k₁ m₂ : ℕ} (hk₁ : 0 < k₁)
    (encode : Fin (m₁*s₁) × Bool → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ)
    {δ₁ ρ : ℝ} {M₁ P r₁ T : ℕ}
    (J : Ideal (𝓞 K)) (B₂ : ℝ) (hJ : J ≠ ⊥) (hB₀ : 0 ≤ B₂)
    (hz : ∀ t l, boundedLetter m₂ l → ∀ i j, IdealClears J (Z (encode t l) i j))
    (hsz : ∀ t l, boundedLetter m₂ l → ∀ (σ : K →+* ℂ) i j, ‖σ (Z (encode t l) i j)‖ ≤ B₂)
    (hnorm : ((k₁ * (3 * 2^k₁) : ℕ) : ℝ) * normalizedLogNorm J ≤ W * Real.log 2)
    (hM : (N₁:ℝ)^m₁ * b ≤ 2^M₁)
    (hsmall : ((waveIndices x).card : ℝ) * (δ₁ + (2 / (2 : ℝ)^bits) * (((Fintype.card X:ℝ)*B₂+1)^(k₁*(3*2^k₁)))) ≤ 1 / 2^(P+1))
    (hsize : ((waveIndices x).card : ℝ) * (δ₁ + (((Fintype.card X:ℝ)*B₂+1)^(k₁*(3*2^k₁)))) ≤ 2^T)
    (hrank : ∀ t : Fin (m₁*s₁) × Bool,
      H₁ * ((8 * (1/x) * N₁ + 4 * (2 : ℝ)^(waveBit t)) *
          (N₁:ℝ)^(m₁-1)) +
          (waveIndices x).card * ρ ≤ r₁)
    (hrd : r₁ ≤ 2^U) (hbits₁ : P+U+(2*U+2*M₁+T+1)+4 ≤ bits)
    (hd₁ : Fintype.card X ≤ 2^(U/2)) (hn : m₁*s₁+1 ≤ U)
    (hu : 1024 ≤ U) (hm : U^400 ≤ 2*U+2*M₁+1) (hp : (2*U+2*M₁+1)*U^3 ≤ P)
    (hx : 0 ≤ x) (hx' : (U:ℝ)^1203 ≤ x^3) 
    (data : Fin d ≃ sliceData H₁ m₁ N₁ s₁)
    (hδ₁ : 0 ≤ δ₁) (hW : ((U + U*(m₁*s₁+1) + (M₁+1)*2 + (3*U+2*M₁+T+4)*(m₁*s₁) + 1 : ℕ) : ℝ) ≤ W)
    (hs : 0 < (m₁*s₁)) (hd : 0 < d) (hsU : ((m₁*s₁ : ℕ) : ℝ) ≤ U)
    (hK : Module.finrank ℚ K ≤ 2^(U^2))
    {Y A I : Type}
    [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (U₀ : (K ≃ₐ[F] K) → Ξ → Matrix X X ℂ)
    (M : (K ≃ₐ[F] K) → Ξ → A → Matrix Y Y ℂ)
    (bound : ℝ) (cost : (K ≃ₐ[F] K) → Ξ → ℕ)
    (rankCost : (K ≃ₐ[F] K) → Ξ → ℕ) (b₁ : ℝ) (B α : ℝ) (hB : 1 ≤ B) (hb : B ≤ (2:ℝ)^W) (ha : 0 ≤ α)
    (hα : α ≤ (2:ℝ)^(-precision a m D - selectionLoss U W - (((U/2 : ℕ) : ℝ)+1+W)*((k₁*(3*2^k₁):ℕ):ℝ)))
    (hwidth : ((3*U+2*M₁+2*T+5 : ℕ) : ℝ) ≤ W)
    (hdeg : (Module.finrank ℚ K : ℝ) ≤ (2 : ℝ)^W)
    (hdisc : logb 2 |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤ W)
    (hbits : (bits : ℝ) ≤ W) (hb₁ : b₁ + α ≤ B) :
    let allowed := fun t : Fin (m₁*s₁) × Bool => fun u : ℤ =>
      |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊
    let ideal := fun (t : Fin (m₁*s₁) × Bool) (u : ℤ) => distinguishedLift e₁ (fullWaveTerm f A₁ D₁ t u)
    (∃ digits : Fin (m₁*s₁) × Bool → ℤ → List Ξ, ∃ E : Fin (m₁*s₁) × Bool → ℤ → Matrix X X ℂ,
      (∀ t u, allowed t u → ((ideal t u - E t u).rank : ℝ) ≤ ρ) ∧
      (∀ t u, allowed t u → ∀ i j, ‖E t u i j - τ (((digits t u).map Z).prod i j)‖ ≤ δ₁) ∧
      (∀ t u, (digits t u).length ≤ k₁ * (3 * 2^k₁)) ∧
      (∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m₂ l ∧ encode t l = a) ∧
      (∀ t u, allowed t u → ∃ d : Fin k₁ → ℤ,
        digits t u = (digitLetters m₂ d).map (encode t))) →
    let good := fun g : K ≃ₐ[F] K => FrequencyBudget
      ((samplingSubgroup e pool haux hdv (fun l => pulledGraph (hc l) (z l))).map
        (act g).toAddEquiv.toAddMonoidHom)
      ((integralSolutions eqns).toAddSubgroup.map (reduceIntegral modulus)) (y ^ r)
    (∀ g, g ≠ 1 → good g → ∀ t l, boundedLetter m₂ l →
      let j := encode t l
      ∃ L E : Matrix X X ℂ, (Z j).map (orbitEmbedding τ g) = U₀ g j + L + E ∧
        L.rank ≤ rankCost g j ∧ (∀ a b, ‖U₀ g j a b‖ ≤ b₁) ∧ ∀ a b, ‖E a b‖ ≤ α) →
    ( ∀ g, g ≠ 1 → good g →
      ∃ i : Matrix ((Y × A) × I) X ℂ, ∃ p : Matrix X ((Y × A) × I) ℂ, p * i = 1 ∧
        (∀ a b, ‖i a b‖ ≤ bound) ∧ (∀ a b, ‖p a b‖ ≤ bound) ∧
      ∀ w : List Ξ, (i * (w.map (U₀ g)).prod * p -
        repeatedBlock I (Matrix.blockDiagonal (fun a => (w.map fun l => M g l a).prod))).rank ≤
        (if w.isEmpty then Fintype.card ((Y × A) × I) - Fintype.card X else 0) +
          (w.map (cost g)).sum) →
    let bad := univ.filter (fun g : K ≃ₐ[F] K => complementEvent
      (fun l : ↥pool => reducedEquationLattice l.val eqns) comp hc
      (fun l => reduceRepresentation (hdv l) act) r g z)
    let s := m₁*s₁
    let t := U^100
    let n := k₁ * (3 * 2^k₁)
    ∀ (B₁ : ℝ) (err fee : ↥bad → ℕ),
    let charge := fun g => n * (err g + fee g)
    (∀ g : ↥bad, ∀ j a i l, ‖M g.val j a i l‖ ≤ B₁) →
    (∀ g : ↥bad, ∀ t l, boundedLetter m₂ l →
      rankCost g.val (encode t l) ≤ err g ∧ cost g.val (encode t l) ≤ fee g) →
    d ≤ 2^U → (waveIndices x).card ≤ 2^U → n ≤ U →
    Fintype.card Y ≤ 2^(U^2) → Fintype.card ((Y × A) × I) ≤ 2^(U^2) →
    0 ≤ bound → bound ≤ (2:ℝ)^W₁ → 0 ≤ B₁ → B₁ ≤ (2:ℝ)^W →
    (∀ g, charge g ≤ 2^(U^2)) →
    ∀ {Γ : Type} [Nonempty Γ] (S : StationFamily s U Γ),
    (∀ p q r v, cartesianLength q r ≤ S.Δ {p,q,r,v}) →
    (∀ p q r v, S.Δ {p,q,r,v} ≤ cartesianLength p q + cartesianLength q r + cartesianLength r v) →
    S.localExtension → S.wireValues → S.diagonals d t → S.comparison d t →
    0 < Fintype.card A → 0 < Fintype.card I → 0 < Fintype.card Y →
    Fintype.card A * Fintype.card I ≤ 2^U →
    (Fintype.card A:ℝ)*Fintype.card I*Fintype.card Y ≤ 2^s*d*(1+1/(U:ℝ)^200) →
    7*log 2 + 600*log U ≤ (s:ℝ)*log 2 - log (Fintype.card A) - 2*log (Fintype.card Y) →
    (∀ j, ((r₁ + (waveIndices x).card * charge j : ℕ):ℝ) ≤
      (Fintype.card A:ℝ)*Fintype.card I*Fintype.card Y*((U:ℝ)^500)⁻¹) →
    Nonempty (NodeOrbitData e pool haux hdv eqns comp hc act r y z ((D : ℝ)^(-a))) := by
  intro allowed ideal stream good h grid bad s t n B₁ err fee charge hblock hcap
  have hbG := nodeSamples τ i hi e pool haux hdv eqns comp hc act r y z hr hy hpool
  obtain ⟨digits,E₁,hE,he,hlen,hden,hall,hJ',hB',hJ₀,E,ε,hsplit,hcost⟩ :=
    streamOrbit allowed encode Z τ.toRingHom ideal J B₂ hJ hB₀ hz hsz hnorm stream
      hk₁ (fun g => g ≠ 1 ∧ good g) (fun g => (orbitEmbedding τ g).toRingHom)
      U₀ rankCost cost hb₁ ha (fun g hg => h g hg.1 hg.2)
      bad (fun g => hbG.1 _ g.property) (Fintype.card ((Y × A) × I) - Fintype.card X)
      err fee hcap
  exact packed_paper (I:=I) e pool haux hdv eqns comp hc act r y z τ i hi fw hr hy hpool
    window e₁ f A₁ D₁ hda ha₁ hd₁' x E₁ Z digits hE he hM hsmall hsize hrank hrd hbits₁
    hd₁ hn hu hm hp hx hx' data (J^n) hJ' hden hδ₁ hW hB' hall hs hd hsU
    hK U₀ E ε M bound cost B α hB hb ha hα hwidth hlen hdeg hdisc hbits hJ₀
    (fun g hg hgood => hsplit g ⟨hg,hgood⟩) grid B₁ charge hblock hcost

end Q484.Upper
