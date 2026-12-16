import Q484.Tensor.UniformGlobal
import Q484.Upper.SelectedIdeal
import Q484.Stopping.JointGridInput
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
theorem assembleLattice {K F : Type} [Field K] [NumberField K]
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
    {H₁ m₁ s₁ : ℕ}
    {k₁ m₂ J₂ : ℕ} {σ₁ W₂ κ₁ : Type}
    [Fintype σ₁] [DecidableEq σ₁]
    [Fintype W₂] [DecidableEq W₂] [Fintype κ₁] [DecidableEq κ₁]
    {k₃ : ℕ} {W₃ κ₃ : Type} [Fintype W₃] [DecidableEq W₃] [Fintype κ₃] [DecidableEq κ₃]
    (hcard : Fintype.card W₃ * modulus ^ k₃ = Fintype.card W₂ * modulus ^ k₁)
    (full : Finset σ₁)
    (idx : ((Fin k₁ → Fin modulus) × (W₂ × JetIndex (fullᶜ).card J₂)) ≃ Fin H₁)
    (key : Fin m₁ ↪ (Fin k₁ → κ₁))
    (S₀ : AddSubgroup (κ → ZMod modulus)) [Fintype S₀]
    (hsame : S₀ = samplingSubgroup e pool haux hdv (fun l => pulledGraph (hc l) (z l)))
    (hi₀ : S₀.index = m₂) (h : κ → ℂ) (hS₀ : sampledBounds h m₂ k₁ modulus S₀)
    (coord : Fin m₁ ≃ ↥full × κ)
    (rest : Fin (m₁*s₁) × Bool → W₂ → (Fin k₁ → κ₁) → (↥full → (Multiplicative S₀)) → ℂ × (σ₁ → ℂ))
    (β : Fin (m₁*s₁) × Bool → W₂ → Fin k₁ → κ₁ → ℂ)
    {X : Type} [Fintype X] [DecidableEq X]

    [Nonempty (sliceData H₁ m₁ modulus s₁)]
    (e₁ : X ≃ Fin H₁ × (↥full → Fin m₂ × (Multiplicative S₀)))
    : ∀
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
    (hM : (modulus:ℝ)^m₁ * (Real.exp (((k₁:ℝ)+6)*m₂*Real.log m₂) ^ Fintype.card (↥full)) ≤ 2^M₁)
    {level : ℕ} (hlevel : max BL BR ≤ (2 : ℝ)^level)
    (hT : U + (U/2+level+1)*(k₁*(3*2^k₁)) + 1 ≤ T)
    (hwave : (waveIndices x).card ≤ 2^U) (hnk : k₁*(3*2^k₁) ≤ U)
    (hrank : ∀ t : Fin (m₁*s₁) × Bool,
      H₁ * ((8 * (1/x) * modulus + 4 * (2 : ℝ)^(waveBit t)) *
          (modulus:ℝ)^(m₁-1)) +
          (waveIndices x).card * ρ ≤ r₁)
    (hrd : r₁ ≤ 2^U) (hbits₁ : P+U+(2*U+2*M₁+T+1)+4 ≤ bits)
    (hd₁ : Fintype.card X ≤ 2^(U/2)) (hn : m₁*s₁+1 ≤ U)
    (hu : 1024 ≤ U) (hm : U^400 ≤ 2*U+2*M₁+1) (hp : (2*U+2*M₁+1)*U^3 ≤ P)
    (hx : 0 ≤ x) (hx' : (U:ℝ)^1203 ≤ x^3) 
    (data : Fin d ≃ sliceData H₁ m₁ modulus s₁)
    (hW : ((U + U*(m₁*s₁+1) + (M₁+1)*2 + (3*U+2*M₁+T+4)*(m₁*s₁) + 1 : ℕ) : ℝ) ≤ W)
    (hs : 0 < (m₁*s₁)) (hd : 0 < d) (hsU : ((m₁*s₁ : ℕ) : ℝ) ≤ U)
    (hK : Module.finrank ℚ K ≤ 2^(U^2))
    {copies : ℕ} (hcopies : 0 < copies)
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
    let v := fun (r : ↥full) (g : Multiplicative S₀) (p : Fin m₁) =>
      if (coord p).1 = r then g.toAdd.val (coord p).2 else 0
    let H₀ := fun (r : ↥full) (p : Fin m₁) => if (coord p).1 = r then h (coord p).2 else 0
    let Ξ := (Fin (m₁*s₁) × Bool) × ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁))
    let encode := fun (t : Fin (m₁*s₁) × Bool) (l : (Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) => (t,l)
    let Z := fun tl : Ξ => Sum.elim (Z₁ tl.1) (Z₂ tl.1) tl.2
    let X₀ := (RetainedBox full m₂ J₂ × (↥full → (Multiplicative S₀))) × W₂
    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m₂ J₂ (Multiplicative S₀)) W₂) idx
    let C := fun t => passiveTransport e₁ e₀ (U₂ t)
    let R := fun t => passiveTransport e₀ e₁ (V₂ t)
    let q := fun t : Fin (m₁*s₁) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ (rest t)) (β t) (key (gridActive t))
    let P₀ := fun (t : Fin (m₁*s₁) × Bool) (l : (Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) => C t * selectionAlphabet modulus Finset.univ (q t)
      (spectatorAction W₂ (labelAction full m₂ J₂)) l * R t
    0 < Fintype.card X →
    (((2^(s₁-1)*⌊x^3/2⌋₊ : ℕ):ℝ) + k₁ * ((2:ℝ)^k₁ * (k₁ * (m₂:ℝ)))) / modulus +
      k₁ * (3 * (2:ℝ)^k₁) * ((r₂:ℝ) / Fintype.card X) ≤ ρ / Fintype.card X →
    (∀ t l, boundedLetter m₂ l → ∀ i j, ‖P₀ t l i j‖ ≤ B₃) →
    (∀ t l, boundedLetter m₂ l → ∃ L E : Matrix X X ℂ,
      (Z (encode t l)).map τ = P₀ t l + L + E ∧ L.rank ≤ r₂ ∧ ∀ i j, ‖E i j‖ ≤ δ₂) →
    let good := fun g : K ≃ₐ[F] K => FrequencyBudget
      (S₀.map
        (act g).toAddEquiv.toAddMonoidHom)
      ((integralSolutions eqns).toAddSubgroup.map (reduceIntegral modulus)) (y ^ r)
    let s := m₁*s₁
    let t := U^100
    let n := k₁ * (3 * 2^k₁)
    let Y := JetIndex (fullᶜ).card J₂ × (W₃ × (Fin k₃ → Fin modulus))
    let V := U*((waveIndices x).card+1)
    copies*V^1000 ≤ modulus^m₁ →
    2^s₁*m₁*2*U^300 ≤ 2^s₁*(modulus/2^s₁) →
    log d + log H₁ + 1 + 7*log 2 + 600*log U ≤ log copies →
    r₁ ≤ Fintype.card X/(2*U^500) →
    (∀ g, g ≠ 1 → good g →
      ∃ (d₀ c₀ w : ℕ) (q₀ : Fin w → ℕ) (hq : ∀ i, NeZero (modulus * q₀ i)),
      letI := hq
      ∃ (u : RegisterGrid Ξ X (Fin c₀) κ₃ W₃ k₃ m₂ J₂ d₀ modulus full q₀) (err fee : ℕ),
      let A₀ := (↥full → AddChar (faceBox (fun i => modulus*q₀ i)) ℂ) × (↥full → Fin c₀)
      let I₀ := ↥full → Fin (tileRows d₀ (∏ i, q₀ i))
      u.bound ≤ bound ∧ (∀ j a i l, ‖u.M j a i l‖ ≤ B₁) ∧ (∀ j, u.cost j ≤ fee) ∧
      (∀ t l, boundedLetter m₂ l →
        let j := encode t l
        ∃ L E : Matrix X X ℂ, (Z j).map (orbitEmbedding τ g) = u.U₀ j + L + E ∧
          L.rank ≤ err ∧ (∀ a b, ‖u.U₀ j a b‖ ≤ b₁) ∧ ∀ a b, ‖E a b‖ ≤ α) ∧
      copies*V^1000 ≤ Fintype.card I₀ ∧
      modulus^m₁ ≤ Fintype.card A₀ * Fintype.card I₀ ∧
      (Fintype.card A₀:ℝ)*Fintype.card I₀ ≤ ((modulus^m₁:ℕ):ℝ)*(1+1/(V:ℝ)^1000) ∧
      (waveIndices x).card*n*err ≤ Fintype.card X/(4*U^500) ∧
      (waveIndices x).card*n*fee ≤ Fintype.card X/(8*U^500)) →
    0 ≤ bound → bound ≤ (2:ℝ)^W₁ → 0 ≤ B₁ → B₁ ≤ (2:ℝ)^W →
    ∀ {Γ : Type}, PlanarInput Γ →
    Nonempty (NodeOrbitData e pool haux hdv eqns comp hc act r y z ((D : ℝ)^(-a))) := by
  intro U₂ V₂ huv hvu x Z₁ Z₂ hk₁ ρ M₁ P r₁ T JL JR BL BR hJL hJR hB₀ hz₁ hz₂ hs₁ hs₂ hnorm
    hM level hlevel hT hwave hnk hrank hrd hbits₁ hd₁ hn hu hm hp hx hx' data hW hs hd hsU
    hK copies hcopies bound B₁ b₁ B α hB hb ha hα hwidth hdeg hdisc hbits hb₁
    r₂ B₃ δ₂ hB₃ hδ₂ hm₂ hrad W₀ hbase hround
  intro v H₀ Ξ encode Z X₀ e₀ C R q P₀ hX budget hP hZ good s t n Y V hcopies' hfloor hlog hr₁ coords
    hbound hWb hB₁ hWB₁ Γ planar
  let f := jointFrequency (N := modulus) coord.toEmbedding
  let A₁ := jointMatrix (fun _ : ↥full => sampleForward (latticePair S₀) (latticeNode h) m₂)
  obtain ⟨D₁,hda,had,ha₁,hd₁',hA⟩ := joint_grid_input S₀ h hS₀ coord.toEmbedding
  have hlab : m₂ * Fintype.card (Multiplicative S₀) = modulus ^ Fintype.card κ := by
    have hc₀ := index_card_multiplicative S₀ m₂ hi₀
    rw [Fintype.card_congr (Multiplicative.toAdd :
      Multiplicative (κ → ZMod modulus) ≃ (κ → ZMod modulus)), Fintype.card_fun, ZMod.card] at hc₀
    exact hc₀.symm
  have hsel : m₁ = Fintype.card κ * full.card := by
    have he := Fintype.card_congr coord
    rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe,mul_comm] at he
    exact he
  obtain ⟨hJ,hz,hsz,hnorm'⟩ := selectedIdeal Z₁ Z₂ JL JR hJL hJR hz₁ hz₂ hs₁ hs₂ hnorm
  have hbgt := (coordinateBudget full e₁ e₀ hsel hlab hX (2^(s₁-1)*⌊x^3/2⌋₊) r₂ ρ).mpr budget
  have hu' : 40 ≤ (U:ℝ) := by exact_mod_cast (le_trans (by decide : 40 ≤ (1024 : ℕ)) hu)
  refine withPlanarInput planar hs hu' hsU hd t ?_
  intro Γ' inst S lower tree extn wires diag atg
  refine uniform_global (κ₃:=κ₃) (hcard:=hcard) (F₁:=↥full → Multiplicative (κ → ZMod modulus)) (b:=Real.exp (((k₁:ℝ)+6)*m₂*Real.log m₂) ^ Fintype.card (↥full)) e pool haux hdv eqns comp hc act r y z τ i hi fw hr hy hpool
    window full idx key v H₀ rest β e₁ f A₁ D₁ hda hA U₂ V₂ huv hvu ha₁ hd₁' x Z hk₁ encode
    (JL * JR) (max BL BR) hJ hB₀ hz hsz hnorm'
    hM hlevel hT hwave hnk hrank hrd hbits₁ hd₁ hn hu hm hp hx hx' data hW hs hd hsU
    hK hcopies bound B₁ b₁ B α hB hb ha hα hwidth hdeg hdisc hbits hb₁
    r₂ B₃ δ₂ hB₃ hδ₂ hm₂ hrad hbase hround hbgt hP hZ hlab hsel hcopies' hfloor hlog hr₁
    ?_ hbound hWb hB₁ hWB₁ S lower tree extn wires diag atg
  intro g hne hg
  have hhg : good g := by unfold good; rw [hsame]; exact hg
  obtain ⟨d₀,c₀,w,q₀,hq,rest₀⟩ := coords g hne hhg
  letI := hq
  obtain ⟨u,err,fee,hbnd,hblock,hcost,split,hi₀,hS,hvol,he,hf⟩ := rest₀
  exact ⟨d₀,c₀,w,q₀,hq,u,err,fee,hbnd,hblock,split,fun t l _ => hcost (encode t l),
    hi₀,hS,hvol,he,hf⟩

end Q484.Upper

