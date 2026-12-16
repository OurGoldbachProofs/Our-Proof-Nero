import Q484.ChartPhysical.Actual
import Q484.ChartPhysical.Envelope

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

theorem installed {I K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [Algebra F ℂ] {k n m₀ r m : ℕ} [NeZero (m₀^k)]
    {V : AbelianVariety F} {Ext : VectorExtension V}
    {ρ : Type} [Fintype ρ] {base : fieldSource F ⟶ Ext.total}
    (C : RegularChart Ext.total base ρ) (params : Ext.parameters (Fin n)) (good : chartGood params)
    (label : (Fin n → ZMod (m₀^k)) →+ fieldRows Ext.total K) (hi : Function.Injective label)
    (ho : ∀ y : fieldRows Ext.total K, (m₀^k) • y = 0 → ∃ v, label v = y)
    (Q : fieldRows Ext.total K) (hf : ∀ g : K ≃ₐ[F] K, g • ((m₀^k) • Q) = (m₀^k) • Q)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin))
    (mark : lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin))
    {exp : lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin) →+ fieldRows Ext.total ℂ}
    (hexp : complexExponential Ext exp)
    (Δ : Fin n → Γ(Ext.total.left,C.U) → Γ(Ext.total.left,C.U))
    (hΔ : SectionDirectionsL (E := Ext) C params good Δ)
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 F)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (d₀ g cc aux : ℕ)
    (D : Fin k → Matrix (Fin (Fintype.card (Fin 1 × Letter (Fin n)))) (Fin (Fintype.card (Fin 1 × Letter (Fin n)))) ℂ)
    (idx : Fin r ≃ Fin k × Fin ⌈X m₀^3⌉₊ × Fin (Fintype.card (Fin 1 × Letter (Fin n))))
    (coord : Fin m ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (Fin ⌈X m₀^3⌉₊ × Fin (Fintype.card (Fin 1 × Letter (Fin n)))))ᶜ)) (Fin k → Fin ⌈X m₀^3⌉₊)) × (Fin k → Letter (Fin n)))
    (active : I → Fin m)
    (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod (m₀^k)))
    (τ₀ : K →ₐ[F] ℂ) (ζ : K) (side : ℕ) (P Wmax : ℝ) (ψ : (K ≃ₐ[F] K) → K →+* ℂ)
    (D₀ d' w₀ : ℕ) (Q₀ : ℝ) (im : F) (him : im^2 = -1)
    (a : ℕ) (ha : d₀+2+(62*(g+1)+4) ≤ a) :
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
    (∑ i, ‖shiftBasisDelta h₀ period t mark i‖) ≤ R →
    Fintype.card X ≤ 2^(auxU k m₀/2) →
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

    physicalOutput X I k K m₀ d₀ R δ τ (fun a l => A (a,l)) ideal) := by
  intro t τ β R J N L cutoff δ d G e Ξ P₂ F₁ M h q hq P₀ X
  intro slot Λ Y idx₀ h₀ freq deg bitsMax Hq letters hlarge hcard data χ₀ hpair
  obtain ⟨Z,hp,hjet⟩ := data
  let cost := fun w => ‖shiftDelta (shiftBasisDelta h₀ period t mark) (freq w)‖
  obtain ⟨bits,poly,hb,hZ,hd,hc,hden⟩ := trueRows (m := m₀) C params good Q label h₀
    J cutoff bitsMax D₀ d' Q₀ im cost Z τ₀ hexp Δ hΔ hp
  have root : (algebraMap F K im)^2 = -1 := by rw [← map_pow,him,map_neg,map_one]
  obtain ⟨henv,hψ⟩ := rowEnvelope poly bits bitsMax (algebraMap F K im) root hb hden
    (((↑(n+1 : ℕ) : ℝ)*(3+Real.log Q₀)+2)*cutoff) (fun u => cost (trueIndex u))
    ((m₀:ℝ)*R) (fun u => shiftBudget _ hlarge slot idx (trueIndex u)) hc
  obtain ⟨w,hw,_,_,hout⟩ := actualLetters (m₀ := m₀) (k := k) label hi ho Q hf period t mark
    p place d₀ g cc aux D idx coord active S τ ζ side P Wmax ψ Z hjet χ₀ hpair
  obtain ⟨rates,physical⟩ := hout hcard
  obtain ⟨corr,U₀,hcorr,hU,hraw,_,hrank,hfinal,_,_⟩ := rates a ha
  subst corr
  exact ⟨Z,poly,bits,hZ,hd,henv,hψ,hb,hden,w,hw,U₀,hU,hraw,hrank,hfinal,physical⟩

end
end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.installed
