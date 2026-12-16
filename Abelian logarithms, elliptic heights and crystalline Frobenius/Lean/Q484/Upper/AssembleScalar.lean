import Q484.Upper.AssembleActual
import Q484.Upper.ActualPrecision
import Q484.Upper.ActualLoss
import Q484.Upper.ActualError
namespace Q484.Upper
open Q484.Main Q484.Stopping Q484.Quant Q484.Spectral Q484.Readout Q484.Criterion
open Q484.Scales Q484.Smooth Real NumberField Finset
open scoped NumberField Classical

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

open Q484.Tensor Q484.Compression
theorem assembleScalar {K F : Type} [Field K] [NumberField K]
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
    {H₁ m₁ N₁ s₁ : ℕ} [NeZero N₁] {F₁ : Type}
    {k₁ m₂ J₂ : ℕ} {σ₁ Λ W₂ κ₁ : Type}
    [Fintype σ₁] [DecidableEq σ₁] [Fintype Λ] [DecidableEq Λ]
    [Fintype W₂] [DecidableEq W₂] [Fintype κ₁] [DecidableEq κ₁]
    (full : Finset σ₁)
    (idx : ((Fin k₁ → Fin N₁) × (W₂ × JetIndex (fullᶜ).card J₂)) ≃ Fin H₁)
    (key : Fin m₁ ↪ (Fin k₁ → κ₁))
    (v : ↥full → Λ → Fin m₁ → ZMod N₁) (H₀ : ↥full → Fin m₁ → ℂ)
    (rest : Fin (m₁*s₁) × Bool → W₂ → (Fin k₁ → κ₁) → (↥full → Λ) → ℂ × (σ₁ → ℂ))
    (β : Fin (m₁*s₁) × Bool → W₂ → Fin k₁ → κ₁ → ℂ)
    {X : Type} [Fintype X] [DecidableEq X]
    [Fintype F₁] [DecidableEq F₁]
    [Nonempty (sliceData H₁ m₁ N₁ s₁)]
    (e₁ : X ≃ Fin H₁ × (↥full → Fin m₂ × Λ)) (f : (Fin m₁ → Fin N₁) ↪ F₁)
    (A₁ : Matrix (↥full → Fin m₂ × Λ) F₁ ℂ) (D₁ : Matrix F₁ (↥full → Fin m₂ × Λ) ℂ)
    {b : ℝ}
    (hda : D₁ * A₁ = 1)
    (hA : ∀ y i, A₁ y (f i) = ∏ j : ↥full, Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N₁) * v j (y j).2 p).val / N₁) *
      characterJet m₂ (∑ p, ((i p).val : ℂ) * H₀ j p) (y j).1)
    (U₂ V₂ : Fin (m₁*s₁) × Bool → Matrix (Fin H₁) (Fin H₁) ℂ) (huv : ∀ t, U₂ t * V₂ t = 1) (hvu : ∀ t, V₂ t * U₂ t = 1)
    (ha₁ : ∀ i k, ‖A₁ i k‖ ≤ b) (hd₁' : ∀ i k, ‖D₁ i k‖ ≤ b)
    (x : ℝ) {Ξ : Type} (Z : Ξ → Matrix X X K)
    (hk₁ : 0 < k₁)
    (encode : Fin (m₁*s₁) × Bool → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ)
    {ρ : ℝ} {M₁ P r₁ T : ℕ}
    (J : Ideal (𝓞 K)) (B₂ : ℝ) (hJ : J ≠ ⊥) (hB₀ : 0 ≤ B₂)
    (hz : ∀ t l, boundedLetter m₂ l → ∀ i j, IdealClears J (Z (encode t l) i j))
    (hsz : ∀ t l, boundedLetter m₂ l → ∀ (σ : K →+* ℂ) i j, ‖σ (Z (encode t l) i j)‖ ≤ B₂)
    (hnorm : ((k₁ * (3 * 2^k₁) : ℕ) : ℝ) * normalizedLogNorm J ≤ W * Real.log 2)
    (hM : (N₁:ℝ)^m₁ * b ≤ 2^M₁)
    {level : ℕ} (hlevel : B₂ ≤ (2 : ℝ)^level)
    (hT : U + (U/2+level+1)*(k₁*(3*2^k₁)) + 1 ≤ T)
    (hwave : (waveIndices x).card ≤ 2^U) (hnk : k₁*(3*2^k₁) ≤ U)
    (hrank : ∀ t : Fin (m₁*s₁) × Bool,
      H₁ * ((8 * (1/x) * N₁ + 4 * (2 : ℝ)^(waveBit t)) *
          (N₁:ℝ)^(m₁-1)) +
          (waveIndices x).card * ρ ≤ r₁)
    (hrd : r₁ ≤ 2^U) (hbits₁ : P+U+(2*U+2*M₁+T+1)+4 ≤ bits)
    (hd₁ : Fintype.card X ≤ 2^(U/2)) (hn : m₁*s₁+1 ≤ U)
    (hu : 1024 ≤ U) (hm : U^400 ≤ 2*U+2*M₁+1) (hp : (2*U+2*M₁+1)*U^3 ≤ P)
    (hx : 0 ≤ x) (hx' : (U:ℝ)^1203 ≤ x^3) 
    (data : Fin d ≃ sliceData H₁ m₁ N₁ s₁)
    (hW : ((U + U*(m₁*s₁+1) + (M₁+1)*2 + (3*U+2*M₁+T+4)*(m₁*s₁) + 1 : ℕ) : ℝ) ≤ W)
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
    (hbits : (bits : ℝ) ≤ W) (hb₁ : b₁ + α ≤ B)
    (r₂ : ℕ) (B₃ δ₂ : ℝ) (hB₃ : 1 ≤ B₃) (hδ₂ : 0 ≤ δ₂)
    (hm₂ : 0 < m₂) (hrad : 2^(s₁-1)*⌊x^3/2⌋₊ < m₂^k₁)
    {W₀ : ℝ} (hbase : B₃ + δ₂ ≤ (2:ℝ)^W₀)
    (hround : δ₂ ≤ (2:ℝ)^(-((P+U+2 : ℕ):ℝ) - (((U/2 : ℕ):ℝ)+1+W₀)*(U:ℝ))) :
    let X₀ := (RetainedBox full m₂ J₂ × (↥full → Λ)) × W₂
    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m₂ J₂ Λ) W₂) idx
    let C := fun t => passiveTransport e₁ e₀ (U₂ t)
    let R := fun t => passiveTransport e₀ e₁ (V₂ t)
    let q := fun t : Fin (m₁*s₁) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ (rest t)) (β t) (key (gridActive t))
    let P₀ := fun t l => C t * selectionAlphabet N₁ Finset.univ (q t)
      (spectatorAction W₂ (labelAction full m₂ J₂)) l * R t
    ((H₁ * Fintype.card (Fin m₁ → Fin N₁) * (2^(s₁-1)*⌊x^3/2⌋₊) +
      (H₁ * ((Fintype.card (↥full → Fin m₂ × Λ) - Fintype.card (Fin m₁ → Fin N₁)) * N₁) +
        k₁ * (Fintype.card (X₀ × (Fin k₁ → Fin N₁)) * (2^k₁ * (k₁*m₂))) +
        k₁ * (3*2^k₁) * r₂ * N₁) : ℕ) : ℝ) ≤ ρ * N₁ →
    (∀ t l, boundedLetter m₂ l → ∀ i j, ‖P₀ t l i j‖ ≤ B₃) →
    (∀ t l, boundedLetter m₂ l → ∃ L E : Matrix X X ℂ,
      (Z (encode t l)).map τ = P₀ t l + L + E ∧ L.rank ≤ r₂ ∧ ∀ i j, ‖E i j‖ ≤ δ₂) →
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
    d ≤ 2^U →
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
  intro X₀ e₀ C R q P₀ budget hP hZ good split grid bad s t n B₁ err fee charge hblock hcost hdu
  let δ₁ : ℝ := 1 / 2^(P+U+2)
  have hδ₁ : 0 ≤ δ₁ := by unfold δ₁; positivity
  obtain ⟨hsmall,hsize,_⟩ := actualPrecision hwave hd₁ hB₀ hlevel
    (show δ₁ ≤ 1 / 2^(P+U+2) from le_rfl) hT hbits₁
  have hε := actualError hd₁ hnk hB₃ hδ₂ hbase hround
    (show (2:ℝ)^(-((P+U+2 : ℕ):ℝ)) ≤ δ₁ by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
      exact le_of_eq (one_div _).symm)
  have hR := actualLoss (n:=m₁) (s:=s₁) (m:=m₂) (k:=k₁) (N:=N₁) x ρ H₁
    (Fintype.card (↥full → Fin m₂ × Λ)) (Fintype.card (X₀ × (Fin k₁ → Fin N₁))) r₂
    (2^(s₁-1)*⌊x^3/2⌋₊) le_rfl budget
  exact assembleActual (I:=I) e pool haux hdv eqns comp hc act r y z τ i hi fw hr hy hpool
    window full idx key v H₀ rest β e₁ f A₁ D₁ hda hA U₂ V₂ huv hvu ha₁ hd₁' x Z hk₁ encode J B₂ hJ hB₀ hz hsz hnorm
    hM hsmall hsize hrank hrd hbits₁ hd₁ hn hu hm hp hx hx' data hδ₁ hW hs hd hsU
    hK U₀ M bound cost rankCost b₁ B α hB hb ha hα hwidth hdeg hdisc hbits hb₁
    r₂ B₃ δ₂ hB₃ hδ₂ hm₂ hrad hε hR hP hZ split grid B₁ err fee hblock hcost hdu hwave hnk

end Q484.Upper



