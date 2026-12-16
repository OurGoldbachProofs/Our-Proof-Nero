import Q484.Tensor.UniformGlobal
import Q484.Upper.SelectedIdeal
import Q484.Upper.ActualSampling
import Q484.Upper.ATGBridge
import Q484.Upper.GlobalBaseBounds
import Q484.Upper.CoordinateBudget
namespace Q484.Upper
open Q484.Main Q484.Stopping Q484.Quant Q484.Spectral Q484.Readout Q484.Criterion
open Q484.Scales Q484.Smooth Real NumberField Finset
open scoped NumberField Classical

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

open Q484.Tensor Q484.Compression
theorem assembleGlobalSelected {K F : Type} [Field K] [NumberField K]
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
    {k₃ : ℕ} {W₃ κ₃ : Type} [Fintype W₃] [DecidableEq W₃] [Fintype κ₃] [DecidableEq κ₃]
    (hcard : Fintype.card W₃ * N₁ ^ k₃ = Fintype.card W₂ * N₁ ^ k₁)
    (full : Finset σ₁)
    (idx : ((Fin k₁ → Fin N₁) × (W₂ × JetIndex (fullᶜ).card J₂)) ≃ Fin H₁)
    (key : Fin m₁ ↪ (Fin k₁ → κ₁))
    (v : ↥full → Λ → Fin m₁ → ZMod N₁) (H₀ : ↥full → Fin m₁ → ℂ)
    (rest : Fin (m₁*s₁) × Bool → W₂ → (Fin k₁ → κ₁) → (↥full → Λ) → ℂ × (σ₁ → ℂ))
    (β : Fin (m₁*s₁) × Bool → W₂ → Fin k₁ → κ₁ → ℂ)
    {X : Type} [Fintype X] [DecidableEq X]
    {κ₂ : Type} [Group F₁] [Group Λ] [Fintype F₁] [DecidableEq F₁]
    [Nonempty (sliceData H₁ m₁ N₁ s₁)]
    (e₁ : X ≃ Fin H₁ × (↥full → Fin m₂ × Λ))
    : ∀ (χ : ↥full → F₁ → Λ →* ℂˣ) (x₀ : ↥full → F₁ → ℂ)
    (sample_hm : Fintype.card F₁ = m₂ * Fintype.card Λ)
    (sample_hmul : ∀ r a b g, χ r (a * b) g = χ r a g * χ r b g)
    (sample_hsep : ∀ r, ∀ g : Λ, g ≠ 1 → ∃ i : F₁, χ r i g ≠ 1)
    (labels : ↥full → Finset κ₂) (z₂ q₂ : ↥full → ℂ) (t₀ : ↥full → κ₂ → ℂ)
    (M₀ A₀ B₀ R₀ H₂ : ℝ) (sample_hm' : (m₂ : ℝ) ≤ Real.exp M₀) (sample_hM : 0 ≤ M₀)
    (sample_hA : 0 ≤ A₀) (sample_hB : 0 ≤ B₀) (sample_hR : 0 ≤ R₀) (sample_hH : 0 ≤ H₂)
    (sample_hr : 1 + R₀ ≤ Real.exp H₂) (sample_ht : ∀ r, (labels r).card * B₀ ≤ m₂ * M₀)
    (sample_hn : ∀ r i, ‖x₀ r i‖ ≤ R₀)
    (sample_hu : ∀ r, 2 * Real.exp (-A₀) ≤ ‖z₂ r / q₂ r‖)
    (sample_hz : ∀ r i a, χ r i = χ r a → ∃ j : ℤ, ∃ l ∈ labels r,
      x₀ r i - x₀ r a = z₂ r * ((j : ℂ) / q₂ r + t₀ r l))
    (sample_hmin : ∀ r i a, χ r i = χ r a → a ≠ i → Real.exp (-B₀) ≤ ‖x₀ r i - x₀ r a‖)
    (f₀ : ↥full → (Fin m₁ → Fin N₁) → F₁) (sample_hf : Function.Injective (fun i r => f₀ r i))
    (sample_hc : ∀ r i g, (χ r (f₀ r i) g : ℂ) = Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N₁) * v r g p).val / N₁))
    (sample_hx : ∀ r i, x₀ r (f₀ r i) = ∑ p, ((i p).val : ℂ) * H₀ r p)
    (U₂ V₂ : Fin (m₁*s₁) × Bool → Matrix (Fin H₁) (Fin H₁) ℂ) (huv : ∀ t, U₂ t * V₂ t = 1) (hvu : ∀ t, V₂ t * U₂ t = 1)
    (x : ℝ)
    (Z₁ : Fin (m₁*s₁) × Bool → (Fin k₁ → ℤ) → Matrix X X K)
    (Z₂ : (Fin (m₁*s₁) × Bool) → Finset (Fin k₁) → Matrix X X K)
    (hk₁ : 0 < k₁)
    {ρ : ℝ} {M₁ P r₁ T : ℕ}
    (JL JR : Ideal (𝓞 K)) (BL BR : ℝ) (hJL : JL ≠ ⊥) (hJR : JR ≠ ⊥) (hB₀ : 0 ≤ max BL BR)
    (hz₁ : ∀ t (v : Fin k₁ → ℤ), (∀ j, (v j).natAbs ≤ m₂) → ∀ x y, IdealClears JL (Z₁ t v x y))
    (hz₂ : ∀ t l x y, IdealClears JR (Z₂ t l x y))
    (hs₁ : ∀ t (v : Fin k₁ → ℤ), (∀ j, (v j).natAbs ≤ m₂) →
      ∀ (σ : K →+* ℂ) x y, ‖σ (Z₁ t v x y)‖ ≤ BL)
    (hs₂ : ∀ t l (σ : K →+* ℂ) x y, ‖σ (Z₂ t l x y)‖ ≤ BR)
    (hnorm : ((k₁ * (3 * 2^k₁) : ℕ) : ℝ) * (normalizedLogNorm JL + normalizedLogNorm JR) ≤ W * Real.log 2)
    (hM : (N₁:ℝ)^m₁ * (Real.exp (m₂ * (2*M₀+A₀+H₂)) ^ full.card) ≤ 2^M₁)
    {level : ℕ} (hlevel : max BL BR ≤ (2 : ℝ)^level)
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
    {baseDim copies : ℕ} (hcopies : 0 < copies)
    (bound B₁ b₁ : ℝ) (B α : ℝ) (hB : 1 ≤ B) (hb : B ≤ (2:ℝ)^W) (ha : 0 ≤ α)
    (hα : α ≤ (2:ℝ)^(-precision a m D - selectionLoss U W - (((U/2 : ℕ) : ℝ)+1+W)*((k₁*(3*2^k₁):ℕ):ℝ)))
    (hwidth : ((3*U+2*M₁+2*T+5 : ℕ) : ℝ) ≤ W)
    (hdeg : (Module.finrank ℚ K : ℝ) ≤ (2 : ℝ)^W)
    (hdisc : logb 2 |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤ W)
    (hbits : (bits : ℝ) ≤ W) (hb₁ : b₁ + α ≤ B)
    (r₂ : ℕ) (B₃ δ₂ : ℝ) (hB₃ : 1 ≤ B₃) (hδ₂ : 0 ≤ δ₂)
    (hm₂ : 0 < m₂) (hrad : 2^(s₁-1)*⌊x^3/2⌋₊ < m₂^k₁)
    {W₀ : ℝ} (hbase : B₃ + δ₂ ≤ (2:ℝ)^W₀)
    (hround : δ₂ ≤ (2:ℝ)^(-((P+U+2 : ℕ):ℝ) - (((U/2 : ℕ):ℝ)+1+W₀)*(U:ℝ))),
    let Ξ := (Fin (m₁*s₁) × Bool) × ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁))
    let encode := fun (t : Fin (m₁*s₁) × Bool) (l : (Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) => (t,l)
    let Z := fun tl : Ξ => Sum.elim (Z₁ tl.1) (Z₂ tl.1) tl.2
    let X₀ := (RetainedBox full m₂ J₂ × (↥full → Λ)) × W₂
    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m₂ J₂ Λ) W₂) idx
    let C := fun t => passiveTransport e₁ e₀ (U₂ t)
    let R := fun t => passiveTransport e₀ e₁ (V₂ t)
    let q := fun t : Fin (m₁*s₁) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ (rest t)) (β t) (key (gridActive t))
    let P₀ := fun (t : Fin (m₁*s₁) × Bool) (l : (Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) => C t * selectionAlphabet N₁ Finset.univ (q t)
      (spectatorAction W₂ (labelAction full m₂ J₂)) l * R t
    0 < Fintype.card X →
    (((2^(s₁-1)*⌊x^3/2⌋₊ : ℕ):ℝ) + k₁ * ((2:ℝ)^k₁ * (k₁ * (m₂:ℝ)))) / N₁ +
      k₁ * (3 * (2:ℝ)^k₁) * ((r₂:ℝ) / Fintype.card X) ≤ ρ / Fintype.card X →
    (∀ t l, boundedLetter m₂ l → ∀ i j, ‖P₀ t l i j‖ ≤ B₃) →
    (∀ t l, boundedLetter m₂ l → ∃ L E : Matrix X X ℂ,
      (Z (encode t l)).map τ = P₀ t l + L + E ∧ L.rank ≤ r₂ ∧ ∀ i j, ‖E i j‖ ≤ δ₂) →
    let good := fun g : K ≃ₐ[F] K => FrequencyBudget
      ((samplingSubgroup e pool haux hdv (fun l => pulledGraph (hc l) (z l))).map
        (act g).toAddEquiv.toAddMonoidHom)
      ((integralSolutions eqns).toAddSubgroup.map (reduceIntegral modulus)) (y ^ r)
    let s := m₁*s₁
    let t := U^100
    let n := k₁ * (3 * 2^k₁)
    let Y := JetIndex (fullᶜ).card J₂ × (W₃ × (Fin k₃ → Fin N₁))
    let V := U*((waveIndices x).card+1)
    m₂ * Fintype.card Λ = N₁^baseDim →
    m₁ = baseDim * full.card →
    copies*V^1000 ≤ N₁^m₁ →
    2^s₁*m₁*2*U^300 ≤ 2^s₁*(N₁/2^s₁) →
    log d + log H₁ + 1 + 7*log 2 + 600*log U ≤ log copies →
    r₁ ≤ Fintype.card X/(2*U^500) →
    (∀ g, g ≠ 1 → good g →
      ∃ (d₀ c₀ w : ℕ) (q₀ : Fin w → ℕ) (hq : ∀ i, NeZero (N₁ * q₀ i)),
      letI := hq
      ∃ (u : GlobalInputs Ξ X (Fin c₀) κ₃ W₃ k₃ m₂ J₂ d₀ N₁ full q₀) (err fee : ℕ),
      let A₀ := (↥full → AddChar (faceBox (fun i => N₁*q₀ i)) ℂ) × (↥full → Fin c₀)
      let I₀ := ↥full → Fin (tileRows d₀ (∏ i, q₀ i))
      ∃ (offset : ℕ) (proper : ℝ) (direction : ↥full → Fin w → ℕ),
      u.bound ≤ bound ∧ 0 ≤ proper ∧
      (∀ ξ l i w a, (u.x ξ l i w a).natAbs ≤ offset) ∧
      (∀ w a i, i ∈ fullᶜ → ‖u.proper w a i‖ ≤ proper) ∧
      (∀ w a, (u.scalar w a).re = 0) ∧
      (∀ w a j i, (u.Δ w a j i).natAbs ≤ direction j i) ∧
      (Fintype.card ((↥full → Fin c₀) × (W₃ × (Fin k₃ → Fin N₁))) : ℝ) *
        (max 1 ((fullᶜ).card * ((Fintype.card κ₃ : ℝ) *
          (((offset : ℕ) : ℝ) * proper)))) ^ J₂ ≤ B₁ ∧
      globalFee (Fin c₀) κ₃ W₃ k₃ m₂ J₂ d₀ N₁ full q₀ offset direction ≤ fee ∧
      (∀ t l, boundedLetter m₂ l →
        let j := encode t l
        ∃ L E : Matrix X X ℂ, (Z j).map (orbitEmbedding τ g) = u.U₀ j + L + E ∧
          L.rank ≤ err ∧ (∀ a b, ‖u.U₀ j a b‖ ≤ b₁) ∧ ∀ a b, ‖E a b‖ ≤ α) ∧
      copies*V^1000 ≤ Fintype.card I₀ ∧
      N₁^m₁ ≤ Fintype.card A₀ * Fintype.card I₀ ∧
      (Fintype.card A₀:ℝ)*Fintype.card I₀ ≤ ((N₁^m₁:ℕ):ℝ)*(1+1/(V:ℝ)^1000) ∧
      (waveIndices x).card*n*err ≤ Fintype.card X/(4*U^500) ∧
      (waveIndices x).card*n*fee ≤ Fintype.card X/(8*U^500)) →
    0 ≤ bound → bound ≤ (2:ℝ)^W₁ → 0 ≤ B₁ → B₁ ≤ (2:ℝ)^W →
    ∀ {Γ : Type}, PlanarInput Γ →
    Nonempty (NodeOrbitData e pool haux hdv eqns comp hc act r y z ((D : ℝ)^(-a))) := by

  intro χ x₀ sample_hm sample_hmul sample_hsep labels z₂ q₂ t₀
    M₀ A₀ B₀ R₀ H₂ sample_hm' sample_hM sample_hA sample_hB sample_hR sample_hH
    sample_hr sample_ht sample_hn sample_hu sample_hz sample_hmin f₀ sample_hf sample_hc sample_hx
    U₂ V₂ huv hvu x Z₁ Z₂ hk₁ ρ M₁ P r₁ T JL JR BL BR hJL hJR hB₀ hz₁ hz₂ hs₁ hs₂ hnorm
    hM level hlevel hT hwave hnk hrank hrd hbits₁ hd₁ hn hu hm hp hx hx' data hW hs hd hsU
    hK baseDim copies hcopies bound B₁ b₁ B α hB hb ha hα hwidth hdeg hdisc hbits hb₁
    r₂ B₃ δ₂ hB₃ hδ₂ hm₂ hrad W₀ hbase hround
  intro Ξ encode Z X₀ e₀ C R q P₀ hX budget hP hZ good s t n Y V hlab hsel hcopies' hfloor hlog hr₁ coords
    hbound hWb hB₁ hWB₁ Γ planar
  obtain ⟨f,A₁,D₁,hf₁,hda,hA,ha₁,hd₁',had⟩ :=
    actualSampling full χ x₀ m₂ sample_hm sample_hmul sample_hsep labels z₂ q₂ t₀
      M₀ A₀ B₀ R₀ H₂ sample_hm' sample_hM sample_hA sample_hB sample_hR sample_hH
      sample_hr sample_ht sample_hn sample_hu sample_hz sample_hmin f₀ sample_hf v H₀
      sample_hc sample_hx
  obtain ⟨hJ,hz,hsz,hnorm'⟩ := selectedIdeal Z₁ Z₂ JL JR hJL hJR hz₁ hz₂ hs₁ hs₂ hnorm
  have hbgt := (coordinateBudget full e₁ e₀ hsel hlab hX (2^(s₁-1)*⌊x^3/2⌋₊) r₂ ρ).mpr budget
  have hu' : 40 ≤ (U:ℝ) := by exact_mod_cast (le_trans (by decide : 40 ≤ (1024 : ℕ)) hu)
  refine withPlanarInput planar hs hu' hsU hd t ?_
  intro Γ' inst S lower tree extn wires diag atg
  refine uniform_global (κ₃:=κ₃) (hcard:=hcard) (F₁:=↥full → F₁) (b:=Real.exp (m₂ * (2*M₀+A₀+H₂)) ^ full.card) e pool haux hdv eqns comp hc act r y z τ i hi fw hr hy hpool
    window full idx key v H₀ rest β e₁ f A₁ D₁ hda hA U₂ V₂ huv hvu ha₁ hd₁' x Z hk₁ encode
    (JL * JR) (max BL BR) hJ hB₀ hz hsz hnorm'
    hM hlevel hT hwave hnk hrank hrd hbits₁ hd₁ hn hu hm hp hx hx' data hW hs hd hsU
    hK hcopies bound B₁ b₁ B α hB hb ha hα hwidth hdeg hdisc hbits hb₁
    r₂ B₃ δ₂ hB₃ hδ₂ hm₂ hrad hbase hround hbgt hP hZ hlab hsel hcopies' hfloor hlog hr₁
    ?_ hbound hWb hB₁ hWB₁ S lower tree extn wires diag atg
  intro g hne hg
  obtain ⟨d₀,c₀,w,q₀,hq,rest₀⟩ := coords g hne hg
  letI := hq
  obtain ⟨u,err,fee,offset,proper,direction,hbnd,hpr,hoff,hproper,hscalar,hdir,hM',hfee,
    split,hi₀,hS,hvol,he,hf⟩ := rest₀
  obtain ⟨hblock,hcost⟩ := globalBounds u offset proper direction hpr hoff hproper hscalar
    hdir hM' hfee
  exact ⟨d₀,c₀,w,q₀,hq,registerGlobal u,err,fee,hbnd,hblock,split,fun t l _ => hcost (encode t l),
    hi₀,hS,hvol,he,hf⟩

end Q484.Upper









