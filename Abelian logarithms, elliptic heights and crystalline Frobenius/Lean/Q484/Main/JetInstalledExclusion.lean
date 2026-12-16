import Q484.Main.JetDiscExclusion
import Q484.ChartPhysical.Installed
import Q484.Compression.PhysicalRegisterSize
import Q484.ReceivingFull.InstalledReceiving
namespace Q484.Main
open Q484.Division Q484.Upper Q484.General Q484.Quant Q484.Scales Filter
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping
open scoped Classical NumberField
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxRecDepth 12000
set_option Elab.async false
set_option exponentiation.threshold 1100
set_option linter.unusedVariables false

open Q484.PositiveSection

open Q484.FourierCut Q484.Corners Q484.Arch Q484.MovingCompare
open scoped Fin.CommRing
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
open Q484.FourierCut Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase Q484.Scales
open Q484.NodeVary Q484.ReceivingFull
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 50000
set_option pp.maxSteps 200
variable {Base : Type} [Field Base] [NumberField Base] [Algebra Base ℂ]
  {Ab : AbelianVariety Base} {Ext : VectorExtension Ab}
variable {Idx : Type} [Fintype Idx]

open Q484.ChartPhysical Q484.Spread

/-- The archimedean and nonarchimedean estimates use the same rows and correction. -/
theorem jet_installed_exclusion
    {exp : lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin) →+ fieldRows Ext.total ℂ}
    (hexp : complexExponential Ext exp) (hs : Function.Surjective exp) {n : ℕ} {ρ : Type} [Fintype ρ]
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin))
    (params : Ext.parameters (Fin n)) (good : chartGood params)
    (f : Ab.variety.left ⟶ space Idx Base) (i : Idx) (hi : f ⁻¹ᵁ U Base i ≠ ⊥)
    {base : fieldSource Base ⟶ Ext.total} (C : RegularChart Ext.total base ρ)
    (hC : (Ext.projection.left ≫ f) ⁻¹ᵁ U Base i ≤ C.U)
    {m stage : ℕ → ℕ} {power dim den : ℕ} (hp : 2 ≤ power)
    (hDim : dim = Fintype.card (Fin power → Letter (Fin n))) (hden : den = 100*dim*power)
    (hj : ∀ᶠ r in atTop, stage r < dim)
    (h : PaperScale m (fun r => degree den r (stage r)))
    (hα : 0 < 1/(den:ℝ)) (d₀ : ℕ) (hd : power + 75 ≤ d₀)
    (poly : MvPolynomial (Fin n) ℚ) (anchor : Fin n → ℤ)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (Δ : Fin n → Γ(Ext.total.left,C.U) → Γ(Ext.total.left,C.U))
    (hΔ : ∀ y : fieldRows Ext.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
        ∀ s i, Lie.eval _ _ ((baseCoordinates ℂ params good).symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
            sectionValue C.U (Δ i s) y.toMul.left hy)
    (P₁ : Fin n → ρ → MvPolynomial ρ Base)
    (hP : letI := (sectionConstants C).toAlgebra
          ∀ i j, aeval C.coord (P₁ i j) = Δ i (C.coord j))
    (p : ℕ) (mark : lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin)) (equations : ℕ → Set (TensorWord (Fin n) power → ℤ))
    (coeff : TensorWord (Fin n) power → ℚ)
    (tests :
    let τ := (2:ℂ)*Real.pi*Complex.I
    let U := scaledPeriod e (baseCoordinates ℂ params good) τ
    ∃ e : ℕ, ∀ᶠ r in atTop,
      let V := equationSpace ℚ (equations r) ⊓ LinearMap.ker (rationalFunctional ℚ coeff)
      let m := m r
      let N := m ^ power
      let bits := Scales.count den r (stage r)
      let b := degree den r (stage r)
      0 < N ∧ ¬p ∣ m ∧ Module.finrank ℚ V + 1 = Module.finrank ℤ (integralSolutions (equations r)) ∧
      ∀ [NeZero N], ∃ S : AddSubgroup (TensorWord (Fin n) power → ZMod N),
        S.index = m ∧ (∀ [Fintype S], sampledBounds (sample power τ U (baseCoordinates ℂ params good mark)) m power N S) ∧
    ∃ w : ℕ, 0 < w ∧ w ≤ Fintype.card (TensorWord (Fin n) power) ∧ w = Module.finrank ℚ V ∧
      ∃ A : Matrix (TensorWord (Fin n) power) (Fin w) ℤ, ∃ R : Matrix (Fin w) (TensorWord (Fin n) power) ℤ,
      (∀ i j, |A i j| ≤ (2:ℤ)^bits) ∧ R * A = 1 ∧
      Function.LeftInverse (ColumnMap N R) (ColumnMap N A) ∧
      (∀ L : ℕ, L ≤ m^4 → ∀ i : Option ((Fin n) → Fin L), ∃ z : Fin w → ℂ,
        ‖Q484.Criterion.gridJet power τ U poly anchor i - (fun g => ∑ j, (A g j : ℂ) * z j)‖ ≤ ((2:ℝ)^(m^4))⁻¹ ∧
        ∀ j, ‖z j‖ ≤ (m:ℝ)^e) ∧
      ∀ g : CoordinateAut (TensorWord (Fin n) power) N,
        let Y := S.map g.toAddEquiv.toAddMonoidHom
        let col := ColumnMap N A
        let T := (Y ⊓ col.range).comap Y.subtype
        let idx := (Y ⊔ col.range).index
        Y.index = m ∧ FrequencyBudget Y col.range b ∧ b ≤ idx ∧
        m * Nat.card (Y.comap col) = idx * N ^ Fintype.card (Fin w) ∧
        Nat.card (Y ⧸ T) * (idx * N ^ w) = N ^ Fintype.card (TensorWord (Fin n) power) ∧
        ∃ isoS : S ≃ (Y ⧸ T) × (Y.comap col), ∀ x : S,
          ColumnMap N R (g x.val) = ColumnMap N R (cosetRep T (isoS x).1).val + (isoS x).2.val)
    [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (hD : SectionDirectionsL (E := Ext) C params good Δ)
    (cc g c e₁ height b₀ : ℕ) (B H₀ G₁ radius δ Hw : ℝ) (hδ : 0 < δ) (hd1 : δ ≤ 1)
    (D₂ d' w₀ : ℕ) (Q₀ : ℝ) (hQ₀ : 1 ≤ Q₀)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (T : ImageTarget) (hT : T.ordinary) (embedding : ℝ × ℝ → T.Y)
    (iso : ∀ x y, T.dist (embedding x) (embedding y) = cartesianLength x y) :
    ∀ᶠ r₁ in atTop,
    let t := baseCoordinates ℂ params good
    let k := power
    let m₀ := m r₁
    let D₀ := degree den r₁ (stage r₁)
    let β := Fin ⌈Q484.Scales.X m₀^3⌉₊
    let R := smoothR m₀
    let J := m₀ * ⌈R⌉₊^(k+65)
    let N := m₀^k
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    let e₀ := targetWord k (flattenShift n)
    let P₂ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₂ (Fin k → β)
    let s := gridS k m₀
    let B₀ := ⌈Q484.Scales.X m₀^3⌉₊
    let r := k*(B₀*d)
    let m := d^k*B₀^k
    0 < N ∧ ¬p ∣ m₀ ∧
    ∀ [NeZero N], ∃ S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N),
    S.index = m₀ ∧ (∀ [Fintype S], sampledBounds (sample k (2*Real.pi*Complex.I)
      (scaledPeriod e t (2*Real.pi*Complex.I)) (t mark)) m₀ k N S) ∧
    ∀ {K : Type} [Field K] [NumberField K]
    [Algebra Base K] [FiniteDimensional Base K]
    [Nonempty ↥(primesOverFinset place (𝓞 K))] [Nonempty (K →ₐ[Base] ℂ)]
    (σ₀ : K →ₐ[Base] ℂ) (imag : Base) (himag : imag ^ 2 = -1)
    (ζ : K) (hζ : ζ^N = 1)
    (h₀ : σ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N)),
    ∀ (D₁ : Matrix (Fin d) (Fin d) ℂ) (hDM : D₁ * shiftBasisMatrix (flattenShift n) e t mark = 1)
      (idx : Fin r ≃ Fin k × β × Fin d)
      (coord : Fin m ≃ ↥full × (Fin k → Letter (Fin n)))
      (label : (Fin n → ZMod N) →+ fieldRows Ext.total K) (hinj : Function.Injective label)
      (ho : ∀ y : fieldRows Ext.total K, N • y = 0 → ∃ v, label v = y)
      (Q : fieldRows Ext.total K) (hfix : ∀ aut : K ≃ₐ[Base] K, aut • (N • Q) = N • Q)
      (side : ℕ) (P Wmax : ℝ) (ψ : (K ≃ₐ[Base] K) → K →+* ℂ),
    let τ := σ₀.toRingHom
    let I := Fin (m*s) × Bool
    let Ξ := I × ((Fin k → ℤ) ⊕ Finset (Fin k))
    let cutoff := ⌈precision 0 m₀ D₀ * R^((d₀+1:ℕ):ℝ)⌉₊
    let slot := fun i : I => activeEmbedding idx (targetGridKey e₀ coord (gridActive (i : I)))
    let Λ := Ξ × (Fin k × β)
    let Y := JetIndex d J × FullGrid (Fin n) N
    let idx₀ := globalJetOrder (FullGrid (Fin n) N) d J
    let h₀ := flattenShift n
    let freq := fun (w : Λ) (i : Fin d) => -towerShift slot m₀ w.1 (idx.symm (w.2.1,w.2.2,i))
    let deg := ((n+1)*(D₂+d'+2)+2)*(cutoff+1)
    let bitsMax := deg*(Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + cutoff/2 + 1
    (∃ raw : Λ → Matrix Y Y K,
      (∀ w, polynomialRowBits C params good Q label (h₀.symm (.inl ())) (shiftBlock h₀)
        idx₀ cutoff bitsMax D₂ d' Q₀ imag ‖shiftDelta (shiftBasisDelta h₀ e t mark) (freq w)‖ (raw w)) ∧
      registerCorrectionJet (m₀ := m₀) (k := k) label hinj ho Q hfix e t mark
        p place d₀ g cc D₀ (fun _ => D₁) idx coord gridActive S τ ζ side P Wmax ψ raw) →
    let s₁ := ⌈R^31⌉₊^2
    ∀ {Cp : Type}
    [NontriviallyNormedField Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [CharZero Cp] [Algebra Base Cp]
    [NormedAlgebra ℚ_[p] Cp]
    (σ : ↥(primesOverFinset place (𝓞 K)) → (K →ₐ[Base] Cp))
    (hσ : ∀ w a, ‖σ w a‖ = ‖algebraMap K (receiveField K p place w) a‖)
    {ep : (Fin n → Cp) → Ext.ambientPoints Cp}
    (ctrl : jetControl Ext params good ep C radius δ)
    (log : Ext.points →+ (Fin n → Cp)) (hlog : Ext.normalizedLog p params log) (point : Ext.points)
    (bShift : ↥(primesOverFinset place (𝓞 K)) → Fin n → ZMod N)
    (accept : ↥(primesOverFinset place (𝓞 K)) → FullGrid (Fin n) N → Prop)
    (zero : ep 0 = 0)
    (hmarked : ∀ w x, receivingPoints Ext (σ w) (gridBlock Q label x none) =
      receivingPoints Ext (σ w) (gridBlock 0 label (discShear (bShift w) x) none) +
        ep (((x.1.val : Cp)/N) • log point))
    (add : ∀ a b : Fin n → Cp, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ep (a+b) = ep a + ep b)
    (ultra : ∀ a b : Cp, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hv : ‖log point‖ < δ/2)
    (ry : ∀ w y, accept w y → ∀ j, rowBound Ext C.U C.coord radius
      (receivingPoints Ext (σ w) (gridBlock 0 label y j)))
    (hrad : 0 < radius)
    (rx : ∀ w x, accept w (discShear (bShift w) x) → ∀ j, rowBound Ext C.U C.coord radius
      (receivingPoints Ext (σ w) (gridBlock Q label x j)))
    {e₂ Cinc : ℕ}
    (sel : gridSelection (E := Ext) C Q label place p g s₁ c e₂ height Cinc H₀ G₁)
    (hg : 0 < g)
    (hTor : Fintype.card (Fin n → ZMod N) = N^(2*g))
    (hcg : Fintype.card (Option (Fin n)) * g ≤ c)
    (hfield : (Module.finrank ℚ K:ℝ)+Q484.Division.rootDiscr K ≤ B*(m₀:ℝ)^e₁)
    (W : Fin d → (Unit ⊕ (Option (Fin n) × ρ)) →
      MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) K)
    (he : ∀ t j, (W t j).totalDegree ≤ b₀)
    (hw : jointEnvelope (K := K) (fun z => ∃ t j a, (W t j).coeff a = z) Hw)
    (hwA : ∀ (ψ : K →+* ℂ) t j m, ‖ψ ((W t j).coeff m)‖ ≤ Real.exp Hw)
    (hG : 0 ≤ Hw)
    (hjet : ∀ x, chartKeep C 0 label x → ∀ j,
      algebraicJet (fun t => zeroWordD W t) (MvPolynomial.aeval (zeroTupleCoord C label x)) (MvPolynomial.X j) =
        letterCoordinates C 0 label ((flattenShift n).symm (.inl ())) (shiftBlock (flattenShift n)) Δ x j)
    (Hpoint : ℝ) (hH : 0 ≤ Hpoint)
    (hpoint : ∀ x (hx : chartKeep C 0 label x), jointEnvelope (K := K)
      (fun z => ∃ j u, sectionValue C.U (C.coord u)
        (gridBlock 0 label x j).toMul.left (hx j) = z) Hpoint)
    (q₁ : ℕ)
    (hq₁ : 0 < q₁)
    (ht₁ : 3 * ((((receivingPlaces K place).card + Fintype.card (InfinitePlace K)) *
      Fintype.card (FullGrid (Fin n) N)) * s₁.choose c) < q₁^c)
    (ha₁ : ∀ w x, (Finset.univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ accept w (x + gridTorsionEmbed (Fin n) N a)).card * q₁ ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N))
    (fw : complexBallApproximation K)
    (hnq : ⌊R^20⌋₊ ≤ q₁) (hP : Hpoint ≤ R^(65:ℝ))
    (vanish : aeval (log point) poly = 0), False := by
  let t := baseCoordinates ℂ params good
  have tower := jet_disc_exclusion hexp hs e t f i hi C hC hp hDim hden hj h hα d₀ hd
    poly anchor ker Δ hΔ P₁ hP p mark equations coeff tests place cc (2*cc) c e₁ B
    targets ord ext flux T hT embedding iso
  obtain ⟨b',hb'⟩ := tower.exists
  let a := d₀+2+(62*(g+1)+4)
  have ha : d₀+2+(62*(g+1)+4) ≤ a := le_rfl
  let z₀ := max (2*((power:ℝ)+65)) (((d₀+10:ℕ):ℝ)/10)
  let b := max 50 (3*(((g:ℝ)+5)*65)+1)
  let f₁ := max (((a+135:ℕ):ℝ)+2) (18*b+1)
  let j := max (f₁+1) (max (3*(10*z₀)+1) (2*(10*z₀+1)+1)+1)
  let C₁ := ((d₀+6:ℕ):ℝ)+1+((j+8)+1)+(power:ℝ)+70+((b':ℝ)+1)+1+20
  have hz₁ : ((d₀+10:ℕ):ℝ) ≤ 10*z₀ :=
    (div_le_iff₀' (by norm_num : (0:ℝ) < 10)).mp (le_max_right _ _)
  have ha' : (d₀:ℝ)-1 ≤ ((a+135:ℕ):ℝ) := by
    have hle : d₀ ≤ a+135 := by omega
    exact (sub_le_self _ zero_le_one).trans (by exact_mod_cast hle)
  have sel := hb' ((a+135:ℕ):ℝ) b f₁ j z₀ C₁ ((d₀+2+(62*(g+1)+4)+130:ℕ):ℝ)
    ha' (le_max_left _ _) (le_max_left _ _) (le_max_right _ _) (le_max_left _ _)
    (le_max_right _ _) (le_max_left _ _) hz₁ le_rfl
  filter_upwards [sel, target_register_size_generic h hp (flattenShift n),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop
      (∑ i, ‖shiftBasisDelta (flattenShift n) e t mark i‖)),
    installed_receiving h hα (by norm_num : (64:ℝ) ≤ 65) ρ power n (Fintype.card (Fin 1 × Letter (Fin n))) p g height c
      b₀ e₁ (show 3*(((g:ℝ)+5)*65)+1 ≤ b from le_max_right _ _) B H₀ G₁ radius δ Hw hδ hd1 d₀ D₂ d' w₀ hd Q₀ hQ₀ a ha]
    with r₁ data hsize hlarge horizon
  intro t₀ k m₀ D₀ β R J N d e₀ P₂ full s B₀ r steps
  refine ⟨data.1,data.2.1,?_⟩
  intro nz
  obtain ⟨S,hS,sampled,run⟩ := @data.2.2 nz
  refine ⟨S,hS,sampled,?_⟩
  intro K _ _ _ _ _ _ σ₀ imag himag ζ hζ h₀ D₁ hDM idx coord label hinj ho Q hfix side P Wmax ψ
  intro τ I Ξ cutoff slot Λ Y idx₀ h₀' freq deg bitsMax letters s₁
  intro Cp _ _ _ _ _ _ σ hσ ep ctrl log hlog point bShift accept zero hmarked add ultra hv
  intro ry hrad rx e₂ Cinc selection hg hTor hcg hfield W he hw hwA hG hjet Hpoint hH hpoint
  intro q₁ hq₁ ht₁ ha₁ fw hnq hpointSize vanish
  obtain ⟨χ₀,_,_,hpair,exclude⟩ := run (σ₀.restrictScalars ℚ) imag himag ζ hζ h₀
  obtain ⟨Z,q,bits,hZ,hdeg,hcq,hAq,hbits,hdenom,w,hw₀,U₀,hU,hraw,hcorr,rates,physical⟩ :=
    Q484.ChartPhysical.installed (m₀ := m₀) (k := k) C params good label hinj ho Q hfix
      e mark hexp Δ hD p place d₀ g cc D₀ (fun _ => D₁) idx coord gridActive S σ₀ ζ side P Wmax
      ψ D₂ d' w₀ Q₀ imag himag a ha hlarge (hsize S).2 letters χ₀ hpair
  have hJ : 0 < J := Nat.mul_pos (Nat.pos_of_ne_zero fun heq => by
    have hh : 0 < m₀^k := data.1
    rw [heq,zero_pow (by omega : k ≠ 0)] at hh
    exact lt_irrefl _ hh) (pow_pos (Nat.ceil_pos.mpr (smoothR_pos _)) _)
  let _ : Nonempty (JetIndex d J) := ⟨⟨fun _ => 0, by simpa [jetDegree] using hJ⟩⟩
  letI := boundedAlphabetFintype (I × Fin k × β) k m₀
  have hprime : ¬ p ∣ N := fun hdiv => data.2.1 ((Fact.out : p.Prime).dvd_of_dvd_pow hdiv)
  have bounds := horizon (A := I) (B' := Fin k × β) place σ hσ ctrl hD σ₀ (flattenShift n) Q
    label log hlog point bShift accept zero hmarked add ultra hprime hv ry hrad rx selection hg
    hTor hcg hfield W he hw hwA hG hjet Hpoint hH hpoint q₁ hq₁ ht₁ ha₁ fw.real hnq
    hpointSize imag himag Z q bits hZ hdeg hcq hAq hbits hdenom cc U₀ hU hraw
  exact exclude D₁ hDM idx coord label hinj q _ Z w (hw₀ τ) U₀ hcorr rates fw hraw
    σ (log point) vanish bShift bounds hfield physical

end Q484.Main
#print axioms Q484.Main.jet_installed_exclusion
