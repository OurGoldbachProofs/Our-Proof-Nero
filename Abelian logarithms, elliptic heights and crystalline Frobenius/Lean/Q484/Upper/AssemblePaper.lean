import Q484.Upper.AssembleWholePhysical
import Q484.Upper.PhysicalWindow
namespace Q484.Upper
open Q484.Main Q484.Stopping Q484.Quant Q484.Spectral Q484.Readout Q484.Criterion
open Q484.Scales Q484.Smooth Real NumberField Finset
open scoped NumberField Classical

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

open Q484.Tensor Q484.Compression
theorem assemblePaper {K F : Type} [Field K] [NumberField K]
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
    {d U m D bits : ℕ} {a W W₁ C H : ℝ}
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
    (x : ℝ) (E₁ : Fin (m₁*s₁) × Bool → ℤ → Matrix X X ℂ)
    {Ξ : Type} (Z : Ξ → Matrix X X K) (digits : Fin (m₁*s₁) × Bool → ℤ → List Ξ)
    {δ₁ B₀ ρ : ℝ} {M₁ P r₁ T : ℕ}
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift e₁ (fullWaveTerm f A₁ D₁ t u) - E₁ t u).rank : ℝ) ≤ ρ)
    (he : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖E₁ t u i j - τ (((digits t u).map Z).prod i j)‖ ≤ δ₁)
    (hM : (N₁:ℝ)^m₁ * b ≤ 2^M₁)
    (hsmall : ((waveIndices x).card : ℝ) * (δ₁ + (2 / (2 : ℝ)^bits) * B₀) ≤ 1 / 2^(P+1))
    (hsize : ((waveIndices x).card : ℝ) * (δ₁ + B₀) ≤ 2^T)
    (hrank : ∀ t : Fin (m₁*s₁) × Bool,
      H₁ * ((8 * (1/x) * N₁ + 4 * (2 : ℝ)^(waveBit t)) *
          (N₁:ℝ)^(m₁-1)) +
          (waveIndices x).card * ρ ≤ r₁)
    (hrd : r₁ ≤ 2^U) (hbits₁ : P+U+(2*U+2*M₁+T+1)+4 ≤ bits)
    (hd₁ : Fintype.card X ≤ 2^(U/2)) (hn : m₁*s₁+1 ≤ U)
    (hu : 1024 ≤ U) (hm : U^400 ≤ 2*U+2*M₁+1) (hp : (2*U+2*M₁+1)*U^3 ≤ P)
    (hx : 0 ≤ x) (hx' : (U:ℝ)^1203 ≤ x^3) 
    (data : Fin d ≃ sliceData H₁ m₁ N₁ s₁)
    (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥)
    (hden : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, IdealClears J (((digits t u).map Z).prod i j))
    (hδ₁ : 0 ≤ δ₁) (hW : ((U + U*(m₁*s₁+1) + (M₁+1)*2 + (3*U+2*M₁+T+4)*(m₁*s₁) + 1 : ℕ) : ℝ) ≤ W)
    (hB₁ : 1 ≤ B₀) (hall : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ (τ : K →+* ℂ) i j, ‖τ (((digits t u).map Z).prod i j)‖ ≤ B₀)
    (hs : 0 < (m₁*s₁)) (hd : 0 < d) (hsU : ((m₁*s₁ : ℕ) : ℝ) ≤ U)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hdim : C + H ≤ ((m₁*s₁ : ℕ) : ℝ) + log d / log 2 + ((U : ℝ)^100)⁻¹)
    (hgap : 1 ≤ ((m₁*s₁ : ℕ) : ℝ) - 2 * H)
    (hK : Module.finrank ℚ K ≤ 2^(U^2))
    {Y A I : Type}
    [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (U₀ E ε : (K ≃ₐ[F] K) → Ξ → Matrix X X ℂ)
    (M : (K ≃ₐ[F] K) → Ξ → A → Matrix Y Y ℂ)
    (bound : ℝ) (cost : (K ≃ₐ[F] K) → Ξ → ℕ)
    {n : ℕ} (B α : ℝ) (hB : 1 ≤ B) (hb : B ≤ (2:ℝ)^W) (ha : 0 ≤ α)
    (hα : α ≤ (2:ℝ)^(-precision a m D - selectionLoss U W - (((U/2 : ℕ) : ℝ)+1+W)*(n:ℝ)))
    (hwidth : ((3*U+2*M₁+2*T+5 : ℕ) : ℝ) ≤ W)
    (hlen : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → (digits t u).length ≤ n)
    (hdeg : (Module.finrank ℚ K : ℝ) ≤ (2 : ℝ)^W)
    (hdisc : logb 2 |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤ W)
    (hbits : (bits : ℝ) ≤ W) (hJ₀ : normalizedLogNorm J ≤ W * log 2) :
    let good := fun g : K ≃ₐ[F] K => FrequencyBudget
      ((samplingSubgroup e pool haux hdv (fun l => pulledGraph (hc l) (z l))).map
        (act g).toAddEquiv.toAddMonoidHom)
      ((integralSolutions eqns).toAddSubgroup.map (reduceIntegral modulus)) (y ^ r)
    ( ∀ g, g ≠ 1 → good g → ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ a ∈ digits t u,
      (Z a).map (orbitEmbedding τ g) = U₀ g a + E g a + ε g a ∧
      ∀ j k, ‖U₀ g a j k‖ ≤ B ∧ ‖U₀ g a j k + ε g a j k‖ ≤ B ∧ ‖ε g a j k‖ ≤ α) →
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
    let k := physicalK (precision a m D) W₁
    let b₀ := physicalBase U s k (physicalW W)
    let L := physicalLength U s b₀ k
    ∀ (plane : NodePlane (Option (↥bad × Bool)) s d t L U C H)
      (G : plane.Ω → OrdinarySystem (ChainSites s)),
    plane.φ = systemValue G d t →
    ∀ (B₁ : ℝ) (charge : ↥bad → ℕ),
    (∀ j : ↥bad, ∀ ω, PhysicalSystem s d t (Fintype.card A)
      (r₁ + (waveIndices x).card * charge j) I Y (G ω) plane.a
      (edgeExpense s (stationAbscissa s U) U C H)) →
    (∀ g : ↥bad, ∀ j a i l, ‖M g.val j a i l‖ ≤ B₁) →
    (∀ g : ↥bad, ∀ j u, |u| ≤ (2 : ℤ)^(waveBit j) * ⌊x^3/2⌋₊ →
      digitCost (Fintype.card ((Y × A) × I) - Fintype.card X)
        (fun _ : Unit => digits j u) (E g.val) (cost g.val) () ≤ charge g) →
    d ≤ 2^U → (waveIndices x).card ≤ 2^U → n ≤ U →
    Fintype.card Y ≤ 2^(U^2) → Fintype.card ((Y × A) × I) ≤ 2^(U^2) →
    0 ≤ bound → bound ≤ (2:ℝ)^W₁ → 0 ≤ B₁ → B₁ ≤ (2:ℝ)^W →
    (∀ g, charge g ≤ 2^(U^2)) →
    Nonempty (NodeOrbitData e pool haux hdv eqns comp hc act r y z ((D : ℝ)^(-a))) := by
  intro good split grid bad s t k b₀ L plane G hφ B₁ charge sys hblock hcost
    hdU hcount hnU hY hdim' hbound₀ hbound hB₂ hB₃ hcharge
  have hs' : s ≤ U := Nat.le_of_succ_le hn
  obtain ⟨nums,hsize',hWW,hpar⟩ := window
  obtain ⟨hL,hN,hkw,hk,hNL,hBW,ht,hs₂,hNL₀,hb',hcut⟩ := hpar s hs'
  have hw₁ : 1 ≤ W := (show (1:ℝ) ≤ ((3*U+2*M₁+2*T+5:ℕ):ℝ) by
    exact_mod_cast (show 1 ≤ 3*U+2*M₁+2*T+5 by omega)).trans hwidth
  obtain ⟨hW₁,hX,hU,_,hT,_⟩ := adaptive_height (bits:=bits) hd₁ hY hcount hnU
    hbound hB₂ hB₃ hw₁ hWW hsize'
  have hbad : Fintype.card (↥bad × Bool) ≤ 2^(U^2) :=
    (nodeSamples τ i hi e pool haux hdv eqns comp hc act r y z hr hy hpool).2.2.le.trans hK
  exact assembleWholePhysical (I:=I) e pool haux hdv eqns comp hc act r y z τ i hi fw hr hy
    hpool nums e₁ f A₁ D₁ hda ha₁ hd₁' x E₁ Z digits hE he hM hsmall hsize hrank hrd hbits₁
    hd₁ hn hu hm hp hx hx' data J hJ hden hδ₁ hW hB₁ hall hs hd hsU hC hH hdim hgap
    hL hK hN U₀ E ε M bound cost B α hB hb ha hα hwidth hlen hdeg hdisc hbits hJ₀ split grid
    plane G hφ b₀ k (2*U^2) (5*U) (physicalW W) (5*U*t) W₁ B₁ charge sys hblock hcost
    hW₁ hkw hX hbound₀ hU hWW hT hB₂ hk hNL hBW ht hs₂ hNL₀
    (physicalEntryCard hs' hdU) (physicalWidthCard hbad hdim')
    ((physicalBlockCard hdim').trans (Nat.pow_le_pow_right (by decide) hNL₀))
    (fun g => physical_charge hu hrd hcount (hcharge g)) hb' (physicalChainCard t hs' hdU) hcut

end Q484.Upper
