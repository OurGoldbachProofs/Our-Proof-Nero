import Q484.ChartPhysical.Installed
import Q484.ChartPhysical.Rank31
import Q484.Compression.PhysicalRegisterSize

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.ChartPhysical
open Q484.PositiveSection
open Q484.FourierCut Q484.Criterion Q484.Tensor Q484.Scales Q484.MovingCompare
open Q484.Upper Q484.Smooth Q484.Stopping Q484.Main Q484.Corners Q484.Compression Q484.Readout Q484.Arch
open scoped Classical Fin.CommRing NumberField
noncomputable section
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Q484.Local Q484.Division Q484.Geometry Q484.TangentBase Q484.Spread Q484.ReceivingFull
set_option linter.unusedVariables false

open Q484.General NumberField IsDedekindDomain Filter MvPolynomial

def Stage {F : Type} [Field F] [NumberField F] [Algebra F ℂ] {k n : ℕ}
    {V : AbelianVariety F} {Ext : VectorExtension V}
    {ρ : Type} [Fintype ρ] {base : fieldSource F ⟶ Ext.total}
    (C : RegularChart Ext.total base ρ) (params : Ext.parameters (Fin n)) (good : chartGood params)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin))
    (mark : lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin))
    (Δ : Fin n → Γ(Ext.total.left,C.U) → Γ(Ext.total.left,C.U))
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 F)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (d₀ g cc aux : ℕ)
    (m₀ height c b₀ e₁ a : ℕ) (α expo B H₀ G₁ radius rad Hw : ℝ)
    (D₀ d' w₀ : ℕ) (Q₀ : ℝ) : Prop :=
    ∀ {I K : Type} [Fintype I] [Field K] [NumberField K] [Algebra F K] {r m : ℕ} [NeZero (m₀^k)]
    (label : (Fin n → ZMod (m₀^k)) →+ fieldRows Ext.total K) (hi : Function.Injective label)
    (ho : ∀ y : fieldRows Ext.total K, (m₀^k) • y = 0 → ∃ v, label v = y)
    (Q : fieldRows Ext.total K) (hf : ∀ g : K ≃ₐ[F] K, g • ((m₀^k) • Q) = (m₀^k) • Q)
    (D : Fin k → Matrix (Fin (Fintype.card (Fin 1 × Letter (Fin n)))) (Fin (Fintype.card (Fin 1 × Letter (Fin n)))) ℂ)
    (idx : Fin r ≃ Fin k × Fin ⌈X m₀^3⌉₊ × Fin (Fintype.card (Fin 1 × Letter (Fin n))))
    (coord : Fin m ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (Fin ⌈X m₀^3⌉₊ × Fin (Fintype.card (Fin 1 × Letter (Fin n)))))ᶜ)) (Fin k → Fin ⌈X m₀^3⌉₊)) × (Fin k → Letter (Fin n)))
    (active : I → Fin m)
    (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod (m₀^k)))
    (τ₀ : K →ₐ[F] ℂ) (ζ : K) (side : ℕ) (P Wmax : ℝ) (ψ : (K ≃ₐ[F] K) → K →+* ℂ)
    (im : F) (him : im^2 = -1),
    let t := baseCoordinates ℂ params good
    let τ := τ₀.toRingHom
    let β := Fin ⌈X m₀^3⌉₊
    let R := smoothR m₀
    let J := m₀ * ⌈R⌉₊^(k+65)
    let N := m₀^k
    let L := jetOrder m₀
    let cutoff := ⌈precision 0 m₀ aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let δ := (1/2:ℝ)^(cutoff/8)
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    let G := Multiplicative (FullGrid (Fin n) N)
    let e := targetWord k (flattenShift n)
    let Ξ := I × ((Fin k → ℤ) ⊕ Finset (Fin k))
    let P₂ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₂ (Fin k → β)
    let M := fun _ : Fin k => shiftBasisMatrix (flattenShift n) period t mark
    let h := pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter (flattenShift n))
    let q := fun _ : Fin k × β => fun x : G => (shiftQ (flattenShift n) N x).toAdd
    let hq : ∀ a, Function.Bijective (q a) := fun _ => (shiftQ (flattenShift n) N).bijective
    let P₀ := allowedLabels β (S.map (targetEquiv N e).toAddMonoidHom : Set _)
    let X := Subtype P₀ × ((RetainedBox F₁ m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J))
    let slot := fun i => activeEmbedding idx (targetGridKey e coord (active i))
    let Λ := Ξ × (Fin k × β)
    let Y := JetIndex d J × FullGrid (Fin n) N
    let idx₀ := globalJetOrder (FullGrid (Fin n) N) d J
    let h₀ := flattenShift n
    let freq := fun (w : Λ) (i : Fin d) => -towerShift slot m₀ w.1 (idx.symm (w.2.1,w.2.2,i))
    let deg := ((n+1)*(D₀+d'+2)+2)*(cutoff+1)
    let bitsMax := deg*(Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + cutoff/2 + 1
    let Hq := (bitsMax:ℝ)*Real.log 2 + Real.log (max 1
      (Real.exp (((↑(n+1 : ℕ) : ℝ)*(3+Real.log Q₀)+2)*cutoff) * Real.exp ((m₀:ℝ)*R) + 2))
    let letters := BoundedAlphabet (I × (Fin k × β)) k m₀
    (∃ raw : Λ → Matrix Y Y K,
      (∀ w, polynomialRowBits C params good Q label (h₀.symm (.inl ())) (shiftBlock h₀)
        idx₀ cutoff bitsMax D₀ d' Q₀ im ‖shiftDelta (shiftBasisDelta h₀ period t mark) (freq w)‖ (raw w)) ∧
      registerCorrectionJet (m₀ := m₀) (k := k) label hi ho Q hf period t mark
        p place d₀ g cc aux D idx coord active S τ ζ side P Wmax ψ raw) →
    ∀ (χ₀ : G → G →* Kˣ),
    (∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
        (u : Fin d → ℤ) (y : G),
      τ (globalShiftChar χ₀ (fun x => (shiftQ (flattenShift n) N x).toAdd) hq
        (fun j => (u j : ZMod N)) y : K) = Complex.exp (2 * Real.pi * Complex.I *
          (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) u)
            (shiftFreq (shiftBaseFreq (flattenShift n)) u) y.toAdd).val / N)) →
    ∃ (raw : Λ → Matrix Y Y K) (poly : letters → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) K)
        (bits : letters → ℕ),
    (∀ u, raw (trueIndex u) = shiftedJet (jetIndices d J) idx₀ 1
      (letterCoeff (poly u) ∘ letterCoordinates C Q label (h₀.symm (.inl ())) (shiftBlock h₀) Δ)) ∧
    (∀ u, (poly u).totalDegree ≤ deg) ∧
    jointEnvelope (K := K) (fun z => ∃ u j, (poly u).coeff j = z) Hq ∧
    (∀ (σ : K →+* ℂ) u j, ‖σ ((poly u).coeff j)‖ ≤ Real.exp Hq) ∧
    (∀ u, bits u ≤ bitsMax) ∧
    (∀ u j, ∃ b c : ℤ, (2:K)^(bits u) * (poly u).coeff j =
      (b:K) + (c:K) * algebraMap F K im) ∧
    ∃ w : ↥(allSelections (Fin k) (β × Fin d)) → P₂ ⊕ (Fin k → β) → K,
    (∀ τ : K →+* ℂ, ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices (Fin k) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter (flattenShift n)))) c j) ∧
    let A := letterBlocks (G := G) P₀ F₁ m₀ L J
      (fun l : Ξ => l.2) towerSign raw w (fun _ : Fin k × β => χ₀) ζ q
    let budget := (m₀:ℝ)*R^((a+135:ℕ):ℝ)
    ∃ U₀ : Matrix (JetIndex d J × FullGrid (Fin n) N) (JetIndex d J × FullGrid (Fin n) N) K,
    let corr := globalBlocks (fun _ : Subtype P₀ =>
      globalShiftJointField (G := G) (RetainedBox F₁ m₀ L) (fun _ : Fin k × β => U₀))
    ((1-U₀).rank:ℝ)*R^31 ≤ Fintype.card (JetIndex d J × FullGrid (Fin n) N) * (2*(cc:ℝ)) ∧
      letterRates p place ((m₀:ℝ)*R^((d₀+2+(62*(g+1)+4)+130:ℕ):ℝ))
        (fun i : Option (Ξ × (Fin k × β)) => Option.elim i 1 raw * U₀) ∧
      ((1-corr).rank:ℝ)*R^29 ≤ Fintype.card X * (8*(cc:ℝ)) ∧
      letterRates p place budget (fun i => A i * corr) ∧
    (0 < Fintype.card X → ∀ {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁),
    let χ := fun _ : Fin k × β => χ₀
    let W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)
    let fr := fun p => globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    let rows := multiJointRows (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) (Fin k × β) G d J
    let E₀ := ((Equiv.refl (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))))).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)) col
    let U := jointMatrix (fun a => simplexSampleU τ (χ a) J (M a.1) (q a))
    let V := jointMatrix (fun a => simplexSampleD τ (χ a) J (D a.1) (q a))
    let u := fun p => coordinatePhase (gridCoefficient (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (globalDirectionValue M h e coord) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p)
    let ideal : I → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X ℂ := fun t l => passiveTransport E₀ E₁ (globalPassiveCore (fr (active t)) row col U) *
      selectionAlphabet N Finset.univ (u (active t)) (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)
        (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) l *
      passiveTransport E₁ E₀ (globalPassiveCore (fr (active t)) row col V.transpose).transpose

    physicalOutput X I k K m₀ d₀ R δ τ (fun a l => A (a,l)) ideal) ∧
    let s₁ := ⌈R^31⌉₊^2
    ∀ {Cp : Type}
    [NontriviallyNormedField Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [CharZero Cp] [Algebra F Cp]
    [NormedAlgebra ℚ_[p] Cp]
    (σ : ↥(primesOverFinset place (𝓞 K)) → (K →ₐ[F] Cp))
    (hσ : ∀ w a, ‖σ w a‖ = ‖algebraMap K (receiveField K p place w) a‖)
    {ep : (Fin n → Cp) → Ext.ambientPoints Cp}
    (ctrl : jetControl Ext params good ep C radius rad)
    (log : Ext.points →+ (Fin n → Cp)) (hlog : Ext.normalizedLog p params log) (point : Ext.points)
    (bShift : ↥(primesOverFinset place (𝓞 K)) → Fin n → ZMod N)
    (accept : ↥(primesOverFinset place (𝓞 K)) → FullGrid (Fin n) N → Prop)
    (zero : ep 0 = 0)
    (hmarked : ∀ w x, receivingPoints Ext (σ w) (gridBlock Q label x none) =
      receivingPoints Ext (σ w) (gridBlock 0 label (discShear (bShift w) x) none) +
        ep (((x.1.val : Cp)/N) • log point))
    (add : ∀ a b : Fin n → Cp, ‖a‖ ≤ rad → ‖b‖ ≤ rad → ep (a+b) = ep a + ep b)
    (ultra : ∀ a b : Cp, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hv : ‖log point‖ < rad/2)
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
    (fw : fullBallApproximation K)
    (hnq : ⌊R^31⌋₊ ≤ q₁) (hP : Hpoint ≤ R^(65:ℝ)) (hprime : ¬p ∣ N),
    let prec := precision α m₀ aux
    let cut := discCutoff bitsMax deg J radius rad (2*prec)
    JetDiscBounds p place σ C Δ h₀ label (log point) bShift m₀ J poly cut ⌊R^31⌋₊ c (2*cc)
      budget prec (prec*R^expo) (prec*R^d₀) raw U₀

theorem interpolation {F : Type} [Field F] [NumberField F] [Algebra F ℂ] {k n : ℕ}
    {V : AbelianVariety F} {Ext : VectorExtension V}
    {ρ : Type} [Fintype ρ] {base : fieldSource F ⟶ Ext.total}
    (C : RegularChart Ext.total base ρ) (params : Ext.parameters (Fin n)) (good : chartGood params)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin))
    (mark : lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin))
    {exp : lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin) →+ fieldRows Ext.total ℂ}
    (hexp : complexExponential Ext exp)
    (Δ : Fin n → Γ(Ext.total.left,C.U) → Γ(Ext.total.left,C.U))
    (hΔ : SectionDirectionsL (E := Ext) C params good Δ)
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 F)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (d₀ g cc : ℕ)
    {seq degs : ℕ → ℕ} (scale : PaperScale seq degs) (hk : 2 ≤ k)
    (height c b₀ e₁ a : ℕ) (α expo B H₀ G₁ radius rad Hw : ℝ)
    (D₀ d' w₀ : ℕ) (Q₀ : ℝ) (hα : 0 < α)
    (hb : 3*(((g:ℝ)+5)*65)+1 ≤ expo) (hr : 0 < rad) (hr1 : rad ≤ 1)
    (hd : k+75 ≤ d₀) (hQ₀ : 1 ≤ Q₀) (ha : d₀+2+(62*(g+1)+4) ≤ a) :
    ∀ᶠ j in atTop, Stage (k := k) C params good period mark Δ p place d₀ g cc (degs j)
      (seq j) height c b₀ e₁ a α expo B H₀ G₁ radius rad Hw D₀ d' w₀ Q₀ := by
  filter_upwards [target_register_size_generic scale hk (flattenShift n),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop
      (∑ i, ‖shiftBasisDelta (flattenShift n) period (baseCoordinates ℂ params good) mark i‖)),
    scale.m_top.eventually (eventually_ge_atTop 1),
    installed_receiving31 scale hα (by norm_num : (64:ℝ) ≤ 65) ρ k n (Fintype.card (Fin 1 × Letter (Fin n))) p g height c
      b₀ e₁ hb B H₀ G₁ radius rad Hw hr hr1 d₀ D₀ d' w₀ hd Q₀ hQ₀ a ha]
    with j hsize hlarge hm horizon
  unfold Stage
  intro I K _ _ _ _ r m nz label hi ho Q hf D idx coord active S τ₀ ζ side P Wmax ψ im him
  intro t τ β R J N L cutoff δ d G e Ξ P₂ F₁ M h q hq P₀ X
  intro slot Λ Y idx₀ h₀ freq deg bitsMax Hq letters data χ₀ hpair
  obtain ⟨Z,poly,bits,hZ,hdeg,hcq,hAq,hbits,hdenom,w,hw₀,U₀,hU,hraw,hcorr,rates,physical⟩ :=
    installed (m₀ := seq j) (k := k) C params good label hi ho Q hf
      period mark hexp Δ hΔ p place d₀ g cc (degs j) D idx coord active S τ₀ ζ side P Wmax
      ψ D₀ d' w₀ Q₀ im him a ha hlarge (hsize S).2 data χ₀ hpair
  refine ⟨Z,poly,bits,hZ,hdeg,hcq,hAq,hbits,hdenom,w,hw₀,U₀,hU,hraw,hcorr,rates,physical,?_⟩
  intro s₁ Cp _ _ _ _ _ _ σ hσ ep ctrl log hlog point bShift accept zero hmarked add ultra hv
  intro ry hrad rx e₂ Cinc selection hg hTor hcg hfield W he hw hwA hG hjet Hpoint hH hpoint
  intro q₁ hq₁ ht₁ ha₁ fw hnq hpointSize hprime
  have hJ : 0 < J := Nat.mul_pos hm (pow_pos (Nat.ceil_pos.mpr (smoothR_pos _)) _)
  let _ : Nonempty (JetIndex d J) := ⟨⟨fun _ => 0, by simpa [jetDegree] using hJ⟩⟩
  letI := boundedAlphabetFintype (I × Fin k × β) k (seq j)
  exact horizon (A := I) (B' := Fin k × β) place σ hσ ctrl hΔ τ₀ (flattenShift n) Q
    label log hlog point bShift accept zero hmarked add ultra hprime hv ry hrad rx selection hg
    hTor hcg hfield W he hw hwA hG hjet Hpoint hH hpoint q₁ hq₁ ht₁ ha₁ fw hnq
    hpointSize im him Z poly bits hZ hdeg hcq hAq hbits hdenom cc U₀ hU hraw

#print axioms interpolation
end
end Q484.ChartPhysical
