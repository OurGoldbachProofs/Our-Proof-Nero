import Q484.Upper.AssembleGlobal
import Q484.Tensor.UniformDimensions
import Q484.Tensor.ActualLabel
namespace Q484.Tensor
open Q484.Upper
open Q484.Main Q484.Stopping Q484.Quant Q484.Spectral Q484.Readout Q484.Criterion
open Q484.Scales Q484.Smooth Real NumberField Finset
open scoped NumberField Classical

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

open Q484.Tensor Q484.Compression
theorem uniform_global {K F : Type} [Field K] [NumberField K]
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
    (hcard : Fintype.card W₃*N₁^k₃ = Fintype.card W₂*N₁^k₁)
    (full : Finset σ₁)
    (idx : ((Fin k₁ → Fin N₁) × (W₂ × JetIndex (fullᶜ).card J₂)) ≃ Fin H₁)
    (key : Fin m₁ ↪ (Fin k₁ → κ₁))
    (v : ↥full → Λ → Fin m₁ → ZMod N₁) (H₀ : ↥full → Fin m₁ → ℂ)
    (rest : (Fin (m₁*s₁) × Bool) → W₂ → (Fin k₁ → κ₁) → (↥full → Λ) → ℂ × (σ₁ → ℂ))
    (β : (Fin (m₁*s₁) × Bool) → W₂ → Fin k₁ → κ₁ → ℂ)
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
      ∃ (u : RegisterGrid Ξ X (Fin c₀) κ₃ W₃ k₃ m₂ J₂ d₀ N₁ full q₀) (err fee : ℕ),
      let A₀ := (↥full → AddChar (faceBox (fun i => N₁*q₀ i)) ℂ) × (↥full → Fin c₀)
      let I₀ := ↥full → Fin (tileRows d₀ (∏ i, q₀ i))
      u.bound ≤ bound ∧ (∀ j a i l, ‖u.M j a i l‖ ≤ B₁) ∧
      (∀ t l, boundedLetter m₂ l →
        let j := encode t l
        ∃ L E : Matrix X X ℂ, (Z j).map (orbitEmbedding τ g) = u.U₀ j + L + E ∧
          L.rank ≤ err ∧ (∀ a b, ‖u.U₀ j a b‖ ≤ b₁) ∧ ∀ a b, ‖E a b‖ ≤ α) ∧
      (∀ t l, boundedLetter m₂ l → u.cost (encode t l) ≤ fee) ∧
      copies*V^1000 ≤ Fintype.card I₀ ∧
      N₁^m₁ ≤ Fintype.card A₀ * Fintype.card I₀ ∧
      (Fintype.card A₀:ℝ)*Fintype.card I₀ ≤ ((N₁^m₁:ℕ):ℝ)*(1+1/(V:ℝ)^1000) ∧
      (waveIndices x).card*n*err ≤ Fintype.card X/(4*U^500) ∧
      (waveIndices x).card*n*fee ≤ Fintype.card X/(8*U^500)) →
    0 ≤ bound → bound ≤ (2:ℝ)^W₁ → 0 ≤ B₁ → B₁ ≤ (2:ℝ)^W →
    ∀ {Γ : Type} [Nonempty Γ] (S : StationFamily s U Γ),
    (∀ p q r v, cartesianLength q r ≤ S.Δ {p,q,r,v}) →
    (∀ p q r v, S.Δ {p,q,r,v} ≤ cartesianLength p q + cartesianLength q r + cartesianLength r v) →
    S.localExtension → S.wireValues → S.diagonals d t → S.comparison d t →
    Nonempty (NodeOrbitData e pool haux hdv eqns comp hc act r y z ((D : ℝ)^(-a))) := by
  intro X₀ e₀ C R q P₀ budget hP hZ good s t n Y V hlab hsel hcopies' hfloor hlog hr₁ coords
    hbound hWb hB₁ hWB₁ Γ inst S lower tree extn wires diag atg
  have hYeq : Fintype.card Y = H₁ := by
    have h := Fintype.card_congr idx
    rw [Fintype.card_fin] at h
    simp only [Y,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at h ⊢
    rw [hcard,← h]
    ac_rfl
  have hYpos : 0 < Fintype.card Y := by
    rw [hYeq]
    exact Nat.zero_lt_of_lt (data ⟨0,hd⟩).1.isLt
  have hXeq : Fintype.card X = N₁^m₁ * Fintype.card Y := by
    rw [Fintype.card_congr e₁,Fintype.card_prod,Fintype.card_fin,
      actualLabelCard full hlab hsel,hYeq,mul_comm]
  have hdu := uniform_data_le data hXeq hYeq hd₁
  have hU : 2 ≤ U := by omega
  have hV : U ≤ V := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  obtain ⟨ha₀,hcap,hsize,hY,vol,gain⟩ := uniform_dimensions data hd hU hV hcopies
    hYpos hXeq hYeq hd₁ hcopies' hfloor (by rw [hYeq]; exact hlog)
  let width := uniformActive (N₁^m₁) copies V
  have hdim : Fintype.card ((Y × Fin width) × Fin copies) ≤ 2^(U^2) := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    rw [mul_assoc,mul_comm]
    exact hsize.trans (Nat.pow_le_pow_right (by decide) (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)))
  refine assembleGlobal (width:=width) (κ₃:=κ₃) (W₃:=W₃) (k₃:=k₃) e pool haux hdv eqns comp hc act r y z τ i hi fw hr hy hpool
    window full idx key v H₀ rest β e₁ f A₁ D₁ hda hA U₂ V₂ huv hvu ha₁ hd₁' x Z hk₁ encode J B₂ hJ hB₀ hz hsz hnorm
    hM hlevel hT hwave hnk hrank hrd hbits₁ hd₁ hn hu hm hp hx hx' data hW hs hd hsU
    hK hcopies bound B₁ b₁ B α hB hb ha hα hwidth hdeg hdisc hbits hb₁
    r₂ B₃ δ₂ hB₃ hδ₂ hm₂ hrad hbase hround budget hP hZ ?_
    hdu hY hdim hbound hWb hB₁ hWB₁ S lower tree extn wires diag atg
    ha₀ hYpos (by simpa only [Fintype.card_fin] using hcap)
    (by simpa only [Fintype.card_fin] using vol) (by simpa only [Fintype.card_fin] using gain)
  intro g hne hg
  obtain ⟨d₀,c₀,w,q₀,hq,rest₀⟩ := coords g hne hg
  letI := hq
  obtain ⟨u,err,fee,hbnd,hM',split,hc',hi₀,hS,hvol,he,hf⟩ := rest₀
  refine ⟨d₀,c₀,w,q₀,hq,u,err,fee,hbnd,hM',split,hc',?_⟩
  exact uniform_fiber_cost (Y:=Y)
    (A:=(↥full → AddChar (faceBox (fun i => N₁*q₀ i)) ℂ) × (↥full → Fin c₀))
    (I:=↥full → Fin (tileRows d₀ (∏ i, q₀ i))) x hU hV hcopies hcopies' hi₀ hXeq
    hS hvol hsize (uniformExtra_scale _ hU hnk) hr₁ he hf

end Q484.Tensor
