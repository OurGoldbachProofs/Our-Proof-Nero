import Q484.Upper.AssembleCompressed
import Q484.Upper.ShiftedEnvelope
import Q484.Upper.SelectionBudget
import Q484.Upper.StationEnvelope
import Q484.Upper.DigitEnvelope
namespace Q484.Upper
open Q484.Main Q484.Stopping Q484.Quant Q484.Spectral Q484.Readout Q484.Criterion
open Q484.Scales Q484.Smooth Real NumberField Finset
open scoped NumberField Classical

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

open Q484.Tensor Q484.Compression
theorem assembleGrid {K F : Type} [Field K] [NumberField K]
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
    (hx : 0 ≤ x) (hx' : (U:ℝ)^1203 ≤ x^3) (w : (Fin (m₁*s₁) → Fin 2) ≃ sliceWords m₁ s₁)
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
    ∃ u : Fin (m₁*s₁) × Bool → ℕ → ℤ,
      (∀ t k, k ∈ waveIndices x → |u t k| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊) ∧
    ∃ corr : Fin (m₁*s₁) × Bool → Matrix X X K,
    ∃ out : Matrix (ChainEnd (m₁*s₁) d) X K, ∃ input : Matrix X (ChainEnd (m₁*s₁) d) K,
    ∃ terms : Fin (m₁*s₁) × Bool → List (K × List ((Fin (m₁*s₁) × Bool) × ↥(waveIndices x))),
      (∀ t (v : K →+* ℂ), ((corr t).map v).rank ≤ r₁) ∧
      (∀ j, (terms j).length = (waveIndices x).card ∧ ∀ c ∈ terms j, c.2.length = 1) ∧
      (∀ (v : K →+* ℂ) j k, ‖v (out j k)‖ ≤ (2:ℝ)^W) ∧
      (∀ (v : K →+* ℂ) j k, ‖v (input j k)‖ ≤ (2:ℝ)^W) ∧
      (∀ (v : K →+* ℂ) j a₁ b₁, stationCost (Fintype.card X)
        (B₀ + (2:ℝ)^(-precision pExp m D - selectionLoss U W))
        ((terms j).map fun c => (v c.1,c.2)) *
        (B₀ + (2:ℝ)^(-precision pExp m D - selectionLoss U W)) + ‖v (corr j a₁ b₁)‖ ≤ (2:ℝ)^W) ∧
      (∀ (v : K →+* ℂ) (n : ℕ) (R : ℝ), 0 ≤ R → ∀ j,
        stationCost n R ((terms j).map fun c => (v c.1, c.2)) ≤
          ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * ((n : ℝ) * 2 * R))) ∧
      let digit := fun l : (Fin (m₁*s₁) × Bool) × ↥(waveIndices x) => digits l.1 (u l.1 l.2)
      let letters := fun l => ((digit l).map Z).prod
      let base := fieldArray letters terms corr (word ∘ w) out input
      ∃ V : (K ≃ₐ[F] K) → ((Fin (m₁*s₁) × Bool) × ↥(waveIndices x)) → Matrix X X ℂ,
      (∀ g, g ≠ 1 → good g →
        (∀ l j k, ‖V g l j k‖ ≤ B₀ + (2:ℝ)^(-precision pExp m D - selectionLoss U W)) ∧
        arrayNorm (orbitSelectionModel τ terms corr (word ∘ w) out input V g) + 1 ≤ (2:ℝ)^W + 1 ∧
        ∃ i : Matrix ((Y × A) × I) X ℂ, ∃ p : Matrix X ((Y × A) × I) ℂ, p * i = 1 ∧
        (∀ a b, ‖i a b‖ ≤ bound) ∧ (∀ a b, ‖p a b‖ ≤ bound) ∧
        ∀ l, (i * V g l * p - repeatedBlock I (Matrix.blockDiagonal
          (fun a => ((digit l).map fun j => M g j a).prod))).rank ≤
          ((digit l).map fun j => (E g j).rank).sum +
            ((if (digit l).isEmpty then Fintype.card ((Y × A) × I) - Fintype.card X else 0) +
              ((digit l).map (cost g)).sum)) ∧
      let model := orbitSelectionModel τ terms corr (word ∘ w) out input V
      let f := orbitEmbedding (F := F) τ
      let bad := univ.filter (fun g : K ≃ₐ[F] K => complementEvent
        (fun l : ↥pool => reducedEquationLattice l.val eqns) comp hc
        (fun l => reduceRepresentation (hdv l) act) r g z)
      ∀ (plane : NodePlane (Option (↥bad × Bool)) (m₁*s₁) d t L U C H),
        (∀ ω, plane.φ ω 0 = 0) →
        (∀ ξ ∈ shiftIdeal (upperQ qExp m D) (powerArray base t),
          (∀ g ∈ bad, ‖f g ξ‖ ≤ (2 : ℝ) ^ (precision pExp m D / 3)) →
          ∃ p : (↥bad × Bool) → ChainEntries (m₁*s₁) d t → Polynomial GaussianInt,
            (∀ j, (∑ v, p v j).natDegree ≤ 2*L) ∧
            (∀ v ω, Nonempty (AssignedData (plane.φ ω) plane.a
              (edgeExpense (m₁*s₁) (stationAbscissa (m₁*s₁) U) U C H) (p v))) ∧
            Nonempty (RoundedFactors (signedArrays model bad) (signedWeights f bad ξ)
              t (fun j => ∑ v, p v j) L (nodeBits U (upperQ qExp m D))
              (precision pExp m D / 3) ((2 : ℝ)^(-((U:ℝ)^380))))) →
      Nonempty (NodeOrbitData e pool haux hdv eqns comp hc act r y z ((D : ℝ)^(-a))) := by
  intro good split grid
  obtain ⟨u,hu',v,hv,hv',corr,out,input,hcR,hc',ho,hi',hcor,hout,hin,terms,eq,st,len,err,
    hbase,G,hG,hnorm,clears,hsize',hτ,hI,hε⟩ :=
    shiftedEnvelope τ (algebraMap F K i) hi bits e₁ f A₁ D₁ hda had ha₁ hd₁' x E₁
      (fun j k => ((digits j k).map Z).prod) hE he hM hsmall hsize hrank hrd hbits₁ hd₁ hn
      hu hm hp hx hx' w data J hJ hden hδ₁ W hW (zero_le_one.trans hB₁) hall
  let digit := fun l : (Fin (m₁*s₁) × Bool) × ↥(waveIndices x) => digits l.1 (u l.1 l.2)
  have hRL := (wave_rank_transfer e₁ f A₁ D₁ hda had ha₁ hd₁' x hx E₁ ρ hE).1
  have hcard := gridSliceBudget s₁ (gridLeft e₁ (waveLeft f A₁)) (gridRight e₁ (waveRight f D₁)) hRL hd₁
  have hW₀ : 0 ≤ W := (Nat.cast_nonneg _).trans hwidth
  have hloss : 0 ≤ selectionLoss U W := by unfold selectionLoss selectionExponent; positivity
  let δ := (2:ℝ)^(-precision pExp m D - selectionLoss U W)
  have hd₂ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (sub_nonpos.mpr ((neg_nonpos.mpr nums.hP).trans hloss))
  obtain ⟨hd₀,hδ,_⟩ := digitEnvelope digit (precision pExp m D) (selectionLoss U W) hd₁
    (fun l => hlen _ _ (hu' l.1 l.2 l.2.property)) hB hb hα
  have hsize₀ := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hδ₁)
    (Nat.cast_nonneg (α:=ℝ) (waveIndices x).card)).trans hsize
  obtain ⟨hP,hPW,_,hT,hR,hout',hin',hstation⟩ :=
    stationEnvelope terms corr out input (by omega : 1 ≤ bits) hrd hd₁ hB₁ hd₀ hd₂
      hsize₀ hwidth hcor hout hin st
  obtain ⟨hC₀,hw,hcost,hprec⟩ := selectionBudget (prec := precision pExp m D) (δ := δ)
    w data hd₁ hcard (by omega) hW₀ (by positivity : 0 ≤ (2:ℝ)^W) hP le_rfl hPW le_rfl
  let out' := out.submatrix (gridEnd w data) id
  let input' := input.submatrix id (gridEnd w data)
  have ho' : ∀ (v : K →+* ℂ) j k, ‖v (out' j k)‖ ≤ (2:ℝ)^W :=
    fun v j k => hout' v _ _
  have hi'' : ∀ (v : K →+* ℂ) j k, ‖v (input' j k)‖ ≤ (2:ℝ)^W :=
    fun v j k => hin' v _ _
  refine ⟨u,hu',corr,out',input',terms,hcR,len,ho',hi'',?_,st,?_⟩
  · intro v j a₁ b₁
    exact (add_le_add (mul_le_mul_of_nonneg_right (hstation v j)
      (zero_le_one.trans (hB₁.trans (le_add_of_nonneg_right hd₀)))) (hT v j a₁ b₁)).trans hR
  exact assembleCompressed (I:=I) e pool haux hdv eqns comp hc act r y z τ i hi fw hr hy
    hpool nums hs hd hsU hC hH hdim hgap hL hK hN Z digit terms corr (word ∘ w) out' input'
    U₀ E ε M bound cost B α B₀ δ ((2:ℝ)^W) _ (selectionC U W) _ (selectionLoss U W)
    (hB₁.trans (le_add_of_nonneg_right hd₀)) hd₀ hP hC₀ hB ha hδ hT hR ho' hi''
    hstation hw hcost hprec G J hG hdeg hdisc hbits hJ₀ hnorm hbase clears hsize' hτ hI hε
    (fun v l => hall _ _ (hu' l.1 l.2 l.2.property) v)
    (fun g hg h l => split g hg h _ _ (hu' l.1 l.2 l.2.property)) grid

end Q484.Upper
