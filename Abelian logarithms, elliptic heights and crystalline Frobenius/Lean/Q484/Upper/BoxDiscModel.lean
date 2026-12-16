import Q484.Upper.BoxRankModel
import Q484.Upper.BoxDiscRaw
import Q484.Upper.BoxRankScale
import Q484.Upper.BoxPackedModel
import Q484.Upper.BoxPhysicalModel
import Q484.Upper.BoxPhysicalCosts
import Q484.Stopping.TargetRegisterSize
import Q484.Upper.BoxPhysicalModelOfGrid
import Q484.Upper.BoxMovingModel
import Q484.Upper.BoxPhysicalGrid
open IsDedekindDomain NumberField
set_option synthInstance.maxSize 8192
set_option exponentiation.threshold 1100
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.Upper
open Q484.FourierCut Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase Q484.Scales
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]

open Q484.Smooth Q484.Local Q484.PositiveSection MvPolynomial
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 420000
open Q484.Stopping Q484.General Q484.Criterion Q484.Tensor Q484.Compression Q484.Corners
theorem boxDiscModel [NumberField K]
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n : ℕ} {σ : Type} [Fintype σ]
    : ∀ (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) (hi : f ⁻¹ᵁ U K i ≠ ⊥)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    {m D : ℕ → ℕ} (h : PaperScale m D) {power : ℕ} (hp : 2 ≤ power)
    {α : ℝ} (hα : 0 < α) (d₀ a₀ e₀ : ℕ) (hd : power + 75 ≤ d₀)
    (poly : MvPolynomial (Fin n) ℚ) (anchor : Fin n → ℤ)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (hΔ : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
        ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
            sectionValue C.U (Δ i s) y.toMul.left hy)
    (P₁ : Fin n → σ → MvPolynomial σ K)
    (cc : ℕ) (hP : letI := (sectionConstants C).toAlgebra
          ∀ i j, aeval C.coord (P₁ i j) = Δ i (C.coord j)),
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    ∀ᶠ b : ℕ in atTop, ∀ T : ℝ, 0 ≤ T →
      let s := ((d₀+6:ℕ):ℝ) + 1 + T + (power:ℝ) + 70 + ((b:ℝ)+1) + 1
      ∀ C₀ z₀ : ℝ, s+20 ≤ C₀ → ((d₀+10:ℕ):ℝ) ≤ 10*z₀ →
      2*((power:ℝ)+65) ≤ z₀ → 0 < d → ∀ᶠ j in atTop,
      let M := m j
      let D₀ := D j
      let N := M^power
      let x := smoothR M
      let P := precision α M D₀

      let J₀ := M * ⌈x⌉₊^(power+65)
      let β := Fin ⌈X M^3⌉₊
      let G := Multiplicative (FullGrid (Fin n) N)
      let k := power*(⌈X M^3⌉₊*d)
      let J := jetOrder M
      let stage := auxU power M
      let y := gridY M
      let V₀ := stage*((waveIndices y).card+1)
      ∀ {F : Type} [Field F] [NumberField F] [Algebra K F] {steps : ℕ} [NeZero N] [Nonempty β] [Nonempty (Fin power)]
        (place : Ideal (𝓞 K)) [place.IsMaximal] (shift₀ : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
        (label : (Fin n → ZMod N) →+ fieldRows E.total F) (hi : Function.Injective label)
        
        (S₀ : AddSubgroup ((Fin power → Letter (Fin n)) → ZMod N))
        (τ₀ : F →+* ℂ) (ζ : F) (hζ : ζ ^ N = 1)
        (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
        (idx : Fin k ≃ Fin power × β × Fin d)
        (slot : (Fin steps × Bool) → Fin power ↪ Fin k)
        (χ₀ : G → G →* Fˣ) (hinj : Function.Injective χ₀) (hχ : ∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b)
        (hpair : ∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
            (u : Fin d → ℤ) (y : G),
          τ₀ (globalShiftChar χ₀ (fun x => (shiftQ (flattenShift n) N x).toAdd) hq
            (fun j => (u j : ZMod N)) y : F) = Complex.exp (2 * Real.pi * Complex.I *
              (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) u)
                (shiftFreq (shiftBaseFreq (flattenShift n)) u) y.toAdd).val / N))
        {w₀ : ℕ} (hw : 0 < w₀) (hw₀ : w₀ ≤ d^power) (A' : Matrix (Fin power → Letter (Fin n)) (Fin w₀) ℤ)
        (enum : Fin (d^power) ≃ (Fin power → Letter (Fin n)))
        (ha : ∀ size : ℕ, size ≤ M ^ a₀ → ∀ x : Option (Fin n → Fin size), ∃ c : Fin w₀ → ℂ,
          ‖Q484.Criterion.gridJet power (2*Real.pi*Complex.I) (scaledPeriod e t (2*Real.pi*Complex.I)) poly anchor x -
            (fun g => ∑ r, (A' g r : ℂ) * c r)‖ ≤ ((2:ℝ)^(M^4))⁻¹ ∧
            ∀ r, ‖c r‖ ≤ (M:ℝ)^e₀)
        (good : ∀ g : CoordinateAut (Fin power → Letter (Fin n)) N,
          let Y := S₀.map g.toAddEquiv.toAddMonoidHom
          Y.index = M ∧ FrequencyBudget Y (ColumnMap N A').range D₀ ∧ D₀ ≤ (Y ⊔ (ColumnMap N A').range).index)
        (prod : ∀ idx : ℕ, D₀ ≤ idx → (D₀:ℝ)^((1/2:ℝ)+2*α*power*(w₀:ℝ)) *
          (∏ t, ‖fun j => A' (enum j) t‖) ≤ (idx:ℝ))
        {size : ℕ} (hsz : size ≤ M^a₀),
      let Ξ := (Fin steps × Bool) × ((Fin power → ℤ) ⊕ Finset (Fin power))
      let places := primesOverFinset place (𝓞 F)
      let idx₀ := globalJetOrder (FullGrid (Fin n) N) d J₀
      let perm : Ideal (𝓞 F) → Equiv.Perm (JetIndex d J₀ × G) := fun v => shiftPerm (jetIndices d J₀) idx₀ (discPermutation shift₀ v)
      let Letters := BoundedAlphabet ((Fin steps × Bool) × (Fin power × β)) power M
      ∀ (q : Letters → MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F) (cut : ℕ),
        (cut:ℝ) ≤ P*x^d₀ → (∀ u, ((q u).totalDegree:ℝ) ≤ P*x^d₀) →
        (∀ ψ : F →ₐ[K] ℂ, ∀ u, simplexMass (MvPolynomial.map ψ.toRingHom (q u)) ≤ (2:ℝ)^(P*x^d₀)) →
      let raw₀ := fun u => shiftedJet (jetIndices d J₀) idx₀ 1
        (fun g j => zeroSpecialize (discLetter (flattenShift n) C label ((flattenShift n).symm (.inl ()))
          (Readout.shiftBlock (flattenShift n)) Δ (q u) cut J₀ g j))
      let raw : Ξ × (Fin power × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (Fin n) F) := boundedExtension M (fun _ : Unit => raw₀) ()
      let r₀ := targetWord power (flattenShift n)
      let w := movingDirection β (jetCoefficients F power anchor poly ∘ r₀)
      let P₀ := allowedLabels β (S₀.map (targetEquiv N r₀).toAddMonoidHom : Set _)
      let χ := fun _ : Fin power × β => χ₀
      let Q₀ := fun _ : Fin power × β => fun x : G => (shiftQ (flattenShift n) N x).toAdd
      let P₂ := ↥((fullSelectionIndices (Fin power) (β × Fin d))ᶜ)
      let full := collapsedFull P₂ (Fin power → β)
      let W₀ := (Fin power × β → JetIndex d J₀)
      let X₀ := Subtype P₀ × ((RetainedBox full M J × (Fin power × β → G)) × W₀)
      let Y := JetIndex (fullᶜ).card J × (((P₂ → ZMod N) × W₀) × (Fin k → Fin N))
      let v := fun t y => A' (enum y) t

      let tol := (2:ℝ)^(-3*P*x^T)
      ∀ (B' : Matrix (Fin w₀) (Fin power → Letter (Fin n)) ℤ) (hBA : B' * A' = 1)
      (hv : ∀ j, ‖v j‖ ≤ (2:ℝ)^(M^2))
      (hq : ∀ t, sideMultiplier (fun t => ‖v t‖) D₀ (2*α*power) (1/2) t ≤ M)
      (t₀ : Fin steps × Bool),
      let total := d^power*full.card
      let H := Fintype.card Y
      let T' := Real.log (Fintype.card (sliceData H total N (gridS power M))) + Real.log H + 1 + 7*Real.log 2 + 600*Real.log stage
      let r := ⌈Real.exp T'⌉₊
      let a := uniformActive (N^total) r V₀
    ∀
      (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)
      (maskCorr : Matrix X₀ X₀ F)
      (U₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)
      (lift : Ideal (𝓞 F) → BoundedAlphabet ((Fin steps × Bool) × (Fin power × β)) power M →
        Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)

      {degree : ℕ} {coeffMass : ℝ}
      (bad : ↥places → ℕ)
      (hl : ∀ v : ↥places, ∀ i, (lift v.val i).rank ≤
        bad v * Fintype.card (JetIndex d J₀) + (1-U₀).rank + (1-corr).rank)
      (hc : (1-corr).rank * ⌊x⌋₊^29 ≤ 2 * cc * Fintype.card (JetIndex d J₀ × G))
      (hb : ∀ v, bad v * ⌊x⌋₊^29 ≤ Fintype.card G)
      (hU : ((1-U₀).rank:ℝ)*x^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ) * (2*(cc:ℝ)))
      (hm : ((1-maskCorr).rank:ℝ)*x^29 ≤ (Fintype.card X₀:ℝ)*(8*(cc:ℝ))),
    let r₁ := Fintype.card X₀ / (8 * stage^500)
    let U := fun (v : Ideal (𝓞 F)) (i : Ξ × (Fin power × β)) => waveShear (perm v) (raw i) * (waveShear (perm v) corr).map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) + (boundedLift M lift v i).map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
    let masks := movingMaskPolynomial P₀ full M J J₀ (towerLetter slot) (movingBlocks P₀ full M J J₀ towerSign w χ ζ Q₀) maskCorr
    (∀ v ∈ places, ∀ (L₁ : List Ξ), L₁.length ≤ power * (3 * 2^power) → ∀ i j,
      let p := (L₁.map (masks (U v))).prod i j
      p.totalDegree ≤ degree ∧ ∀ τ : F →ₐ[ℚ] ℂ, ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤ coeffMass) →
    PhysicalModel places (fun v => masks (U v)) power degree coeffMass ∧
    ∀ v ∈ places, ∀ (node : Fin n → Fin size) (φ : F →ₐ[K] ℂ),
    OrbitFiber (m₂:=M) (fun l => (masks (U v) l).map (eval (fun i => ((node i).val : F))))
      φ.toRingHom (fun t l => (t,l)) Y (Fin a) (Fin r) stage r₁ y
      ((2:ℝ)^((M:ℝ)^(10:ℝ))) ((2:ℝ)^(P*x^(3*(10*z₀)+1)))
      ((2:ℝ)^(P*x^(2*(10*z₀+1)+1))) (tol+tol) := by
  intro e t f i hi base C hC m D h power hp α hα d₀ a₀ e₀ hd poly anchor ker Δ hΔ P₁ cc hP d
  filter_upwards [boxRankModel hexp hs e t f i hi C hC h hp hα d₀ a₀ e₀ hd poly anchor ker Δ hΔ P₁ cc hP] with b hb'
  intro T hT s C₀ z₀ hC₀ hz₀ hz hd'
  filter_upwards [hb' T hT C₀ z₀ hC₀ hz₀ hz hd'] with j run
  intro M D₀ N x P J₀ β G k J stage y V₀ F _ _ _ steps _ _ _ place _ shift₀ label hinj₀
  intro S₀ τ₀ ζ hζ h₀ idx slot χ₀ hinj hχ hpair w₀ hw hw₀ A' enum ha good prod size hsz Ξ places idx₀ perm Letters
  intro q cut hcut hdeg hmass raw₀ raw r₀ w P₀ χ Q₀ P₂ full W₀ X₀ Y v tol B' hBA hv hq t₀ total H T' r a
  intro corr maskCorr U₀ lift degree coeffMass bad hl hc hb hU hm
  let shift := fun v => if hv : v ∈ places then shift₀ ⟨v,hv⟩ else 0
  have model := run (F:=F) (steps:=steps) places shift label hinj₀ S₀ τ₀ ζ hζ h₀ idx slot χ₀ hinj hχ hpair
    hw hw₀ A' enum ha good prod hsz raw
  refine model ?_ B' hBA hv hq t₀ perm corr maskCorr U₀ lift (boxDiscPermutation (d:=d) shift₀ J₀) (degree:=degree) (coeffMass:=coeffMass) bad hl hc hb hU hm
  intro ψ l hl f' hf' a'
  let u : Letters := ((l.1,a'),⟨l.2,hl⟩)
  refine ⟨q u,cut,hcut,hdeg u,hmass ψ u,?_⟩
  have hw := boundedExtension_apply M (fun _ : Unit => raw₀) () l.1 l.2 a' hl
  exact hw.trans (boxDiscRaw J₀ (discLetter (flattenShift n) C label ((flattenShift n).symm (.inl ()))
    (Readout.shiftBlock (flattenShift n)) Δ (q u) cut J₀))
end Q484.Upper
#print axioms Q484.Upper.boxDiscModel
