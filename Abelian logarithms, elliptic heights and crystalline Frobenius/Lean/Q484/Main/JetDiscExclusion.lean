import Q484.Main.JetCorrBudget
import Q484.Main.JetTowerExclusion
import Q484.Main.JetDiscMultiplicative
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
set_option maxHeartbeats 670000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 50000
set_option pp.maxSteps 200
variable {Base : Type} [Field Base] [NumberField Base] [Algebra Base ℂ]
  {Ab : AbelianVariety Base} {Ext : VectorExtension Ab}
variable {Idx : Type} [Fintype Idx]

/-- Use the actual receiving shear and the same polynomial family at every complex embedding. -/
theorem jet_disc_exclusion
    {exp : lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin) →+ fieldRows Ext.total ℂ}
    (hexp : complexExponential Ext exp) (hs : Function.Surjective exp) {n : ℕ} {σ : Type} [Fintype σ]
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin))
    (t : lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (f : Ab.variety.left ⟶ space Idx Base) (i : Idx) (hi : f ⁻¹ᵁ U Base i ≠ ⊥)
    {base : fieldSource Base ⟶ Ext.total} (C : RegularChart Ext.total base σ)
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
        ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
            sectionValue C.U (Δ i s) y.toMul.left hy)
    (P₁ : Fin n → σ → MvPolynomial σ Base)
    (hP : letI := (sectionConstants C).toAlgebra
          ∀ i j, aeval C.coord (P₁ i j) = Δ i (C.coord j))
    (p : ℕ) (mark : lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin)) (equations : ℕ → Set (TensorWord (Fin n) power → ℤ))
    (coeff : TensorWord (Fin n) power → ℚ)
    (tests :
    let τ := (2:ℂ)*Real.pi*Complex.I
    let U := scaledPeriod e t τ
    ∃ e : ℕ, ∀ᶠ r in atTop,
      let V := equationSpace ℚ (equations r) ⊓ LinearMap.ker (rationalFunctional ℚ coeff)
      let m := m r
      let N := m ^ power
      let bits := Scales.count den r (stage r)
      let b := degree den r (stage r)
      0 < N ∧ ¬p ∣ m ∧ Module.finrank ℚ V + 1 = Module.finrank ℤ (integralSolutions (equations r)) ∧
      ∀ [NeZero N], ∃ S : AddSubgroup (TensorWord (Fin n) power → ZMod N),
        S.index = m ∧ (∀ [Fintype S], sampledBounds (sample power τ U (t mark)) m power N S) ∧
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
    (cc b₀ c e₁ : ℕ) (B : ℝ)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (T : ImageTarget) (hT : T.ordinary) (embedding : ℝ × ℝ → T.Y)
    (iso : ∀ x y, T.dist (embedding x) (embedding y) = cartesianLength x y) :
    ∀ᶠ b' : ℕ in atTop, ∀ (E b f₁ j z₀ C₁ Ereg : ℝ),
    (d₀:ℝ)-1 ≤ E → E+2 ≤ f₁ → 50 ≤ b → 18*b+1 ≤ f₁ → f₁+1 ≤ j →
    max (3*(10*z₀)+1) (2*(10*z₀+1)+1)+1 ≤ j →
    2*((power:ℝ)+65) ≤ z₀ → ((d₀+10:ℕ):ℝ) ≤ 10*z₀ →
    ((d₀+6:ℕ):ℝ)+1+((j+8)+1)+(power:ℝ)+70+((b':ℝ)+1)+1+20 ≤ C₁ →
    ∀ᶠ r₁ in atTop,
    let k := power
    let m₀ := m r₁
    let D₀ := degree den r₁ (stage r₁)
    let β := Fin ⌈Q484.Scales.X m₀^3⌉₊
    let R := smoothR m₀
    let J := m₀ * ⌈R⌉₊^(k+65)
    let N := m₀^k
    let L := jetOrder m₀
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    let G := Multiplicative (FullGrid (Fin n) N)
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
    let prec := precision (1/(den:ℝ)) m₀ D₀
    let δ := (1/2:ℝ)^(⌈precision 0 m₀ D₀ * R^((d₀+1:ℕ):ℝ)⌉₊ / 8)
    ∀ {K : Type} [Field K] [NumberField K]
    [Algebra Base K] [FiniteDimensional Base K]
    [Nonempty ↥(primesOverFinset place (𝓞 K))] [Nonempty (K →ₐ[Base] ℂ)]
    (σ₀ : K →ₐ[ℚ] ℂ) (imag : Base) (himag : imag ^ 2 = -1)
    (ζ : K) (hζ : ζ^N = 1)
    (h₀ : σ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N)),
      ∃ χ₀ : G → G →* Kˣ, Function.Injective χ₀ ∧ (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧
        (∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
            (u : Fin d → ℤ) (y : G),
          σ₀ (globalShiftChar χ₀ (fun x => (shiftQ (flattenShift n) N x).toAdd) hq
            (fun j => (u j : ZMod N)) y : K) = Complex.exp (2 * Real.pi * Complex.I *
              (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) u)
                (shiftFreq (shiftBaseFreq (flattenShift n)) u) y.toAdd).val / N)) ∧
    ∀ (D₁ : Matrix (Fin d) (Fin d) ℂ) (hDM : D₁ * shiftBasisMatrix (flattenShift n) e t mark = 1)
      (idx : Fin r ≃ Fin k × β × Fin d)
      (coord : Fin m ≃ ↥full × (Fin k → Letter (Fin n)))
      (label : (Fin n → ZMod N) →+ fieldRows Ext.total K) (hinj : Function.Injective label),
    let τ := σ₀.toRingHom
    let I := Fin (m*s) × Bool
    let Ξ := I × ((Fin k → ℤ) ⊕ Finset (Fin k))
    let M := fun _ : Fin k => shiftBasisMatrix (flattenShift n) e t mark
    let h := pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter (flattenShift n))
    let P₀ := allowedLabels β (↑(S.map (targetEquiv N e₀).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))
    let X := Subtype P₀ × ((RetainedBox full m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J))
    letI : DecidableEq X := Classical.typeDecidableEq X
    let sign : Ξ → ℤ := towerSign
    let Q := fun _ : Fin k × β => fun x : G => (shiftQ (flattenShift n) N x).toAdd
    let Letters := BoundedAlphabet (I × (Fin k × β)) k m₀
    ∀ (q : Letters → MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) K) (cut : ℕ)
      (Z : Ξ × (Fin k × β) → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (coeff : ↥(allSelections (Fin k) (β × Fin d)) → (P₂ ⊕ (Fin k → β)) → K)
    (hw : ∀ i j, τ (coeff i j) = expandMatrix (fullSelectionIndices (Fin k) (β × Fin d))
      (fullDirectionMatrix β h) i j)
    (C₀ : Matrix (JetIndex d J × G) (JetIndex d J × G) K),
    let A := letterBlocks P₀ full m₀ L J (fun l : Ξ => l.2) sign Z coeff (fun _ => χ₀) ζ Q
    let corr := globalBlocks (fun _ : Subtype P₀ =>
      globalShiftJointField (RetainedBox full m₀ L) (fun _ : Fin k × β => C₀))
    ∀ (hcorr : ((1-corr).rank:ℝ)*R^29 ≤ Fintype.card X * (8*(cc:ℝ)))
    (rates : letterRates p place ((m₀:ℝ)*R^E) (fun i => A i * corr))
    (fw : complexBallApproximation K)
    (regRate : letterRates p place ((m₀:ℝ)*R^Ereg)
      (fun i : Option (Ξ × (Fin k × β)) =>
        Option.elim i (1 : Matrix (JetIndex d J × FullGrid (Fin n) N)
          (JetIndex d J × FullGrid (Fin n) N) K) Z *
        (show Matrix (JetIndex d J × FullGrid (Fin n) N)
          (JetIndex d J × FullGrid (Fin n) N) K from C₀))),
    ∀ {Ω : Type} [NormedField Ω] [Algebra Base Ω] [CharZero Ω]
    (σ : ↥(primesOverFinset place (𝓞 K)) → (K →ₐ[Base] Ω))
    (v : Fin n → Ω) (hf : aeval v poly = 0)
    (bShift : ↥(primesOverFinset place (𝓞 K)) → Fin n → ZMod N)
    (bounds : JetDiscBounds p place σ C Δ (flattenShift n) label v bShift m₀ J q cut
      ⌊R^20⌋₊ c b₀ ((m₀:ℝ)*R^E) prec (prec*R^b) (prec*R^d₀) Z C₀)
    (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ B*(m₀:ℝ)^e₁),
    (0 < Fintype.card X → ∀ {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁),
    let χ := fun _ : Fin k × β => χ₀
    let W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)
    let q := fun _ : Fin k × β => fun y : G => (shiftQ (flattenShift n) N y).toAdd
    let hq : ∀ a, Function.Bijective (q a) := fun _ => (shiftQ (flattenShift n) N).bijective
    let fr := fun p => globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e₀ coord p))) J
    let rows := multiJointRows (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) (Fin k × β) G d J
    let E₀ := ((Equiv.refl (Subtype (allowedLabels β (↑(S.map (targetEquiv N e₀).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))))).prodCongr rows).trans (globalPassiveRow (targetGridLabels e₀ S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)) col
    let U := jointMatrix (fun a => simplexSampleU τ (χ a) J (M a.1) (q a))
    let V := jointMatrix (fun a => simplexSampleD τ (χ a) J (D₁) (q a))
    let u := fun p => coordinatePhase (gridCoefficient (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) (targetGridEmbedding e₀ coord)
        (globalLabelValue S coord) (globalDirectionValue M h e₀ coord) (globalBothRest M h S))
        (uniformGridOffset e₀ coord idx p J) (targetGridEmbedding e₀ coord p)
    let ideal : I → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X ℂ := fun t l => passiveTransport E₀ E₁ (globalPassiveCore (fr (gridActive t)) row col U) *
      selectionAlphabet N Finset.univ (u (gridActive t)) (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)
        (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) l *
      passiveTransport E₁ E₀ (globalPassiveCore (fr (gridActive t)) row col V.transpose).transpose

    physicalOutput X I k K m₀ d₀ R δ τ (fun a l => A (a,l)) ideal) →
    False := by
  have tower := jet_tower_exclusion hexp hs e t f i hi C hC hp hDim hden hj h hα d₀ hd
    poly anchor ker Δ hΔ P₁ hP p mark equations coeff tests place cc (1+b₀) c e₁ B
    targets ord ext flux T hT embedding iso
  filter_upwards [tower] with b' hb'
  intro E b f₁ j z₀ C₁ Ereg hE hf hb huf hj₁ hz hz₀ hz₁ hC₁
  filter_upwards [hb' E b f₁ j z₀ C₁ hE hf hb huf hj₁ hz hz₀ hz₁ hC₁, jet_corr_scale h power hα Ereg b] with r₁ data hscale
  intro k m₀ D₀ β R J N L d G e₀ P₂ full s B₀ r steps
  refine ⟨data.1,data.2.1,?_⟩
  intro nz
  obtain ⟨S,hS,sampled,run⟩ := @data.2.2 nz
  refine ⟨S,hS,sampled,?_⟩
  intro prec δ K _ _ _ _ _ _ σ₀ imag himag ζ hζ h₀
  obtain ⟨χ₀,hinj,hχ,hpair,exclude⟩ := run σ₀ imag himag ζ hζ h₀
  refine ⟨χ₀,hinj,hχ,hpair,?_⟩
  intro D₁ hDM idx coord label hlabel τ I Ξ M ht₀ P₀ X sign Q Letters
  intro q cut Z coeff₀ hw C₀ A corr hcorr rates fw regRate
  intro Ω _ _ _ σ₁ v hf₁ bShift bounds hfield split
  obtain ⟨hcut,hdegree,hmass,x,hx,unmarked,lift,bad,hπ,hl,hc,hbad,hd₁,hA,henv,hshift⟩ := bounds.multiplicative
  let translation := fun w : Ideal (𝓞 K) =>
    if hw : w ∈ primesOverFinset place (𝓞 K) then bShift ⟨w,hw⟩ else 0
  have start := exclude D₁ hDM idx coord label hlabel q cut hcut hdegree hmass
    Z coeff₀ hw C₀ hcorr rates fw
  have shift := start translation (discAutomorphism bShift) (fun _ _ => rfl)
    (discJetPerm bShift d J) unmarked lift (discJetPerm_apply bShift d J) bad hl hc hbad
  obtain ⟨den₀,hden₀,he,hclear,hbound⟩ :=
    jet_corr_budget (G := FullGrid (Fin n) N) (d := d) (J := J)
      p place (Subtype P₀) (RetainedBox full m₀ L) (Fin k × β) Z C₀ regRate hscale
  have budget := shift (fun _ => Real.exp (prec*R^b)) hd₁ hA (fun _ => le_rfl) henv
    den₀ hden₀ he hclear hbound (Ω := Ω) σ₁ x v hx hf₁ hshift hfield
  exact budget split

end Q484.Main
#print axioms Q484.Main.jet_disc_exclusion
