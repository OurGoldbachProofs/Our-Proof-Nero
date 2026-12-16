import Q484.Upper.AssembleGrid
import Q484.Upper.PhysicalGrid
import Q484.Spectral.SystemZero
namespace Q484.Upper
open Q484.Main Q484.Stopping Q484.Quant Q484.Spectral Q484.Readout Q484.Criterion
open Q484.Scales Q484.Smooth Real NumberField Finset
open scoped NumberField Classical

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

open Q484.Tensor Q484.Compression
theorem assemblePhysical {K F : Type} [Field K] [NumberField K]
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
    {d t L U m D N bits : ℕ} {a W C H : ℝ}
    {qExp pExp : ℝ} (nums : NodeNumbers U t m D a W qExp pExp)
    {H₁ m₁ N₁ s₁ : ℕ} [NeZero N₁] {Y₁ F₁ : Fin m₁ → Type}
    {X : Type} [Fintype X] [DecidableEq X]
    [∀ j, Fintype (Y₁ j)] [∀ j, DecidableEq (Y₁ j)]
    [∀ j, Fintype (F₁ j)] [∀ j, DecidableEq (F₁ j)]
    [Nonempty (sliceData H₁ m₁ N₁ s₁)]
    
    (e₁ : X ≃ Fin H₁ × (∀ j, Y₁ j)) (f : ∀ j, Fin N₁ ↪ F₁ j)
    (A₁ : ∀ j, Matrix (Y₁ j) (F₁ j) ℂ) (D₁ : ∀ j, Matrix (F₁ j) (Y₁ j) ℂ)
    {b : Fin m₁ → ℝ}
    (hda : ∀ j, D₁ j * A₁ j = 1) (had : ∀ j, A₁ j * D₁ j = 1)
    (ha₁ : ∀ j i k, ‖A₁ j i k‖ ≤ b j) (hd₁' : ∀ j i k, ‖D₁ j i k‖ ≤ b j)
    (x : ℝ) (E₁ : Fin (m₁*s₁) × Bool → ℤ → Matrix X X ℂ)
    {Ξ : Type} (Z : Ξ → Matrix X X K) (digits : Fin (m₁*s₁) × Bool → ℤ → List Ξ)
    {δ₁ B₀ ρ : ℝ} {M₁ P r₁ T : ℕ}
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift e₁ (piMatrix (waveTerm f A₁ D₁ t u)) - E₁ t u).rank : ℝ) ≤ ρ)
    (he : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖E₁ t u i j - τ (((digits t u).map Z).prod i j)‖ ≤ δ₁)
    (hM : (∏ j, ((N₁ : ℝ) * b j)) ≤ 2^M₁)
    (hsmall : ((waveIndices x).card : ℝ) * (δ₁ + (2 / (2 : ℝ)^bits) * B₀) ≤ 1 / 2^(P+1))
    (hsize : ((waveIndices x).card : ℝ) * (δ₁ + B₀) ≤ 2^T)
    (hrank : ∀ t : Fin (m₁*s₁) × Bool,
      H₁ * ((8 * (1/x) * N₁ + 4 * (2 : ℝ)^(waveBit t)) *
          ∏ k ∈ Finset.univ.erase (gridActive t), (Fintype.card (Y₁ k) : ℝ)) +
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
    (hL : L ≤ 2^N) (hK : Module.finrank ℚ K ≤ 2^N) (hN : (N : ℝ) ≤ (U : ℝ)^2)
    {Y A I : Type}
    [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (U₀ E ε : (K ≃ₐ[F] K) → Ξ → Matrix X X ℂ)
    (M : (K ≃ₐ[F] K) → Ξ → A → Matrix Y Y ℂ)
    (bound : ℝ) (cost : (K ≃ₐ[F] K) → Ξ → ℕ)
    {n : ℕ} (B α : ℝ) (hB : 1 ≤ B) (hb : B ≤ (2:ℝ)^W) (ha : 0 ≤ α)
    (hα : α ≤ (2:ℝ)^(-precision pExp m D - selectionLoss U W - (((U/2 : ℕ) : ℝ)+1+W)*(n:ℝ)))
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
    ∀ (plane : NodePlane (Option (↥bad × Bool)) s d t L U C H)
      (G : plane.Ω → OrdinarySystem (ChainSites s)),
    plane.φ = systemValue G d t →
    ∀ (b₀ k L₀ J₁ W₀ J₂ : ℕ) (W₁ B₁ : ℝ) (charge : ↥bad → ℕ),
    (∀ j : ↥bad, ∀ ω, PhysicalSystem s d t (Fintype.card A)
      (r₁ + (waveIndices x).card * charge j) I Y (G ω) plane.a
      (edgeExpense s (stationAbscissa s U) U C H)) →
    (∀ g : ↥bad, ∀ j a i l, ‖M g.val j a i l‖ ≤ B₁) →
    (∀ g : ↥bad, ∀ j u, |u| ≤ (2 : ℤ)^(waveBit j) * ⌊x^3/2⌋₊ →
      digitCost (Fintype.card ((Y × A) × I) - Fintype.card X)
        (fun _ : Unit => digits j u) (E g.val) (cost g.val) () ≤ charge g) →
    1 ≤ W₁ → 6*W₁ ≤ (k:ℝ) → (Fintype.card X : ℝ) ≤ (2:ℝ)^W₁ →
    0 ≤ bound → bound ≤ (2:ℝ)^W₁ → W ≤ W₁ →
    (let Z₁ := max 1 (((Fintype.card Y : ℝ)*B₁)^n)
     ((waveIndices x).card : ℝ)*((1+2/(2:ℝ)^bits)*((Fintype.card Y : ℝ)*2*Z₁))*Z₁ ≤ (2:ℝ)^W₁) →
    0 ≤ B₁ → precision pExp m D / 3 ≤ k →
    b₀+k+1+t*((b₀+k+1)+s*((b₀+k+1)+(b₀+k+1))+(b₀+k+1)) ≤ L →
    (2:ℝ)^W+1 ≤ 2^W₀ → t ≤ 2^L₀ → s+2 ≤ 2^L₀ → N ≤ L₀ →
    Fintype.card (Entry s d) ≤ 2^J₁ →
    Fintype.card (AssignedWidth (fun _ : ↥bad × Bool => Fintype.card A)
      (fun _ => I) (fun _ => Y)) ≤ 2^L₀ →
    Fintype.card (Fin (Fintype.card A) × (I × Y)) ≤ 2^L₀ →
    (∀ j, r₁ + (waveIndices x).card * charge j ≤ 2^L₀) →
    U^380+2*L₀+k+W₀*t+3+J₁+L₀+(2*k+2*L₀+5)*(s+1)+k+2*L₀+6 ≤ b₀ →
    Fintype.card (ChainEntries s d t) ≤ 2^J₂ →
    J₂+2*L₀+6+(5*L₀+6)*(s+2)*t+U^380 ≤ nodeBits U (upperQ qExp m D) →
    Nonempty (NodeOrbitData e pool haux hdv eqns comp hc act r y z ((D : ℝ)^(-a))) := by
  intro good split grid bad s plane G hφ b₀ k L₀ J₁ W₀ J₂ W₁ B₁ charge sys hblock
    hcost hW₁ hkw hX hU₀ hU hWW hT hB₂ hk hNL hBW ht hs' hNL₀ hcard hw hI' hρ hb' hchain hcut
  obtain ⟨u,hu',corr,out,input,terms,hcR,len,ho,hi',hstat,hst,V,hV,build⟩ :=
    assembleGrid (I:=I) e pool haux hdv eqns comp hc act r y z τ i hi fw hr hy hpool nums
      e₁ f A₁ D₁ hda had ha₁ hd₁' x E₁ Z digits hE he hM hsmall hsize hrank hrd hbits₁
      hd₁ hn hu hm hp hx hx' (reversedBits (m₁*s₁)) data J hJ hden hδ₁ hW hB₁ hall
      hs hd hsU hC hH hdim hgap hL hK hN U₀ E ε M bound cost B α hB hb ha hα hwidth hlen
      hdeg hdisc hbits hJ₀ split grid
  have hbG := nodeSamples τ i hi e pool haux hdv eqns comp hc act r y z hr hy hpool
  have hbV := fun g : ↥bad => hV g.val (hbG.1 _ g.property).1 (hbG.1 _ g.property).2
  have hn' := Nat.pow_le_pow_right (by decide : 0 < 2) hNL₀
  refine build plane ?_ ?_
  · intro ω
    rw [hφ]
    exact (G ω).zero _
  intro ξ _ hξ
  rw [hφ]
  let digit := fun l : (Fin (m₁*s₁) × Bool) × ↥(waveIndices x) => digits l.1 (u l.1 l.2)
  exact physicalGrid τ bad G plane.a (edgeExpense s (stationAbscissa s U) U C H)
    t L b₀ k (nodeBits U (upperQ qExp m D)) L₀ J₁ W₀ U J₂ bits n r₁ x ((2:ℝ)^W)
    B₁ (B₀ + (2:ℝ)^(-precision pExp m D - selectionLoss U W)) bound W₁ (precision pExp m D / 3)
    charge sys digit V (fun g => M g.val) (fun g => E g.val) (fun g => cost g.val)
    terms corr out input (fun g => (hbV g).2.2) ho hi'
    (hB₁.trans (le_add_of_nonneg_right (by positivity))) (fun g => (hbV g).1)
    hstat hst (fun l => hlen _ _ (hu' l.1 l.2 l.2.property)) hblock len hcR
    (fun g l => hcost g _ _ (hu' l.1 l.2 l.2.property)) hW₁ hkw hX hU₀ hU
    (by positivity) (Real.rpow_le_rpow_of_exponent_le (by norm_num) hWW) hT hB₂ hk hNL hBW
    ht hs' (hbG.2.2.le.trans (hK.trans hn')) hcard hw hI' hρ hb' (hL.trans hn')
    hchain hcut (fun g => (hbV g).2.1) ξ hξ

end Q484.Upper
