import Q484.Upper.BoxMovingModel
import Q484.Readout.NodePresented
import Q484.Readout.NodeGridResolve
import Q484.Upper.BoxNaturalWitness
import Q484.Readout.NodeFieldUniform
open NumberField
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
set_option Elab.async false
set_option maxHeartbeats 360000
open Q484.Stopping Q484.General Q484.Criterion Q484.Tensor Q484.Compression Q484.Corners
theorem boxPhysicalModelOfGrid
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
    (hP : letI := (sectionConstants C).toAlgebra
          ∀ i j, aeval C.coord (P₁ i j) = Δ i (C.coord j)),
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    (
    ∃ c : ℕ, ∀ᶠ b : ℕ in atTop, ∀ T : ℝ, 0 ≤ T →
      let s := ((d₀+6:ℕ):ℝ) + 1 + T + (power:ℝ) + 70 + ((b:ℝ)+1) + 1
      ∀ C₀ z₀ : ℝ, s+20 ≤ C₀ → ((d₀+10:ℕ):ℝ) ≤ 10*z₀ →
      ∀ᶠ j in atTop,
      let M := m j
      let D₀ := D j
      let N := M^power
      let x := smoothR M
      let P := precision α M D₀
      let side := ⌊(M:ℝ)*(D₀:ℝ)^(2*α)*x^C₀⌋₊
      let J₀ := M * ⌈x⌉₊^(power+65)
      let β := Fin ⌈X M^3⌉₊
      let G := Multiplicative (FullGrid (Fin n) N)
      ∀ {F T₀ : Type} [Field F] [NumberField F] [Algebra K F] {k : ℕ} [NeZero N] [Nonempty β]
        (label : (Fin n → ZMod N) →+ fieldRows E.total F) (hi : Function.Injective label)
        (ψ : F →ₐ[K] ℂ) (shift : Fin n → ZMod N) (J : ℕ)
        (S₀ : AddSubgroup ((Fin power → Letter (Fin n)) → ZMod N))
        (τ₀ : F →+* ℂ) (ζ : F) (hζ : ζ ^ N = 1)
        (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
        (idx : Fin k ≃ Fin power × β × Fin d)
        (slot : T₀ → Fin power ↪ Fin k)
        (χ₀ : G → G →* Fˣ) (hinj : Function.Injective χ₀) (hχ : ∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b)
        (hpair : ∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
            (u : Fin d → ℤ) (y : G),
          τ₀ (globalShiftChar χ₀ (fun x => (shiftQ (flattenShift n) N x).toAdd) hq
            (fun j => (u j : ZMod N)) y : F) = Complex.exp (2 * Real.pi * Complex.I *
              (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) u)
                (shiftFreq (shiftBaseFreq (flattenShift n)) u) y.toAdd).val / N))
        {w₀ count : ℕ} (A' : Matrix (Fin power → Letter (Fin n)) (Fin w₀) ℤ)
        (enum : Fin count ≃ (Fin power → Letter (Fin n)))
        (ha : ∀ size : ℕ, size ≤ M ^ a₀ → ∀ x : Option (Fin n → Fin size), ∃ c : Fin w₀ → ℂ,
          ‖Q484.Criterion.gridJet power (2*Real.pi*Complex.I) (scaledPeriod e t (2*Real.pi*Complex.I)) poly anchor x -
            (fun g => ∑ r, (A' g r : ℂ) * c r)‖ ≤ ((2:ℝ)^(M^4))⁻¹ ∧
            ∀ r, ‖c r‖ ≤ (M:ℝ)^e₀)
        (good : ∀ g : CoordinateAut (Fin power → Letter (Fin n)) N,
          let Y := S₀.map g.toAddEquiv.toAddMonoidHom
          Y.index = M ∧ FrequencyBudget Y (ColumnMap N A').range D₀ ∧ D₀ ≤ (Y ⊔ (ColumnMap N A').range).index)
        (prod : ∀ idx : ℕ, D₀ ≤ idx → (D₀:ℝ)^((1/2:ℝ)+2*α*power*(w₀:ℝ)) *
          (∏ t, ‖fun j => A' (enum j) t‖) ≤ (idx:ℝ))
        {size : ℕ} (hsz : size ≤ M^a₀) (node : Fin n → Fin size),
      let Ξ := T₀ × ((Fin power → ℤ) ⊕ Finset (Fin power))
      let order := fun x : JetIndex d J₀ × G => (x.2.toAdd, (globalJetOrder G d J₀ x).2)
      ∀ raw : Ξ × (Fin power × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (Fin n) F),
      (∀ l : Ξ, boundedLetter M l.2 → ∀ f, towerLetter slot l = Sum.inl f → ∀ a : Fin power × β,
        ∃ (q : MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F) (cut : ℕ),
          (cut : ℝ) ≤ P * x^d₀ ∧ (q.totalDegree:ℝ) ≤ P * x^d₀ ∧
          simplexMass (MvPolynomial.map ψ.toRingHom q) ≤ (2:ℝ)^(P*x^d₀) ∧
          raw (l,a) = ((polyGridJet (jetIndices d J₀)
            (discLetter (flattenShift n) C label ((flattenShift n).symm (.inl ()))
              (Readout.shiftBlock (flattenShift n)) Δ q cut J₀)).map zeroSpecialize).submatrix order order) →
      let r₀ := targetWord power (flattenShift n)
      let z := fun i => ((node i).val : F)
      let Z := fun l => (raw l).map (MvPolynomial.eval z)
      let w := (movingDirection β (jetCoefficients F power anchor poly ∘ r₀)).map (MvPolynomial.eval z)
      let P₀ := allowedLabels β (S₀.map (targetEquiv N r₀).toAddMonoidHom : Set _)
      let χ := fun _ : Fin power × β => dualCharacter χ₀ (markMulEquiv shift)
      let Q₀ := fun _ : Fin power × β => fun x : G => (shiftQ (flattenShift n) N x).toAdd
      let full := collapsedFull ↥((fullSelectionIndices (Fin power) (β × Fin d))ᶜ) (Fin power → β)
      let Z₀ := letterBlocks P₀ full M J J₀ (towerLetter slot) towerSign Z w χ ζ Q₀
      let tol := (2:ℝ)^(-3*P*x^T)
      ∃ (Sg : AddSubgroup ((Fin power → Letter (Fin n)) → ZMod N)) (B L : Fin power → Matrix (Fin d) (Fin d) ℂ)
        (direction : (Fin power → Fin d) → ℂ) (u : Fin w₀ → ℂ) (W : ℝ) (index : ℕ),
        (∀ g, ‖direction g‖ ≤ (M:ℝ)^c) ∧
        (∀ t, L t * B t = 1) ∧ (∀ t i j, ‖B t i j‖ ≤ (M:ℝ)^c) ∧
        (∀ t i j, ‖L t i j‖ ≤ (M:ℝ)^c) ∧ (∀ t, ‖u t‖ ≤ (2:ℝ)^(M^2)) ∧
        (∀ g, ‖globalFullTransform B direction g - ∑ t, (A' (r₀ g) t : ℂ)*u t‖ ≤ ((2:ℝ)^(M^4))⁻¹) ∧
        W ≤ 2^(P*x^(10*z₀)) ∧
        BoxSharpStageInput (sharpδ := (2:ℝ)^(-4*P*x^T)) (Pwide := P) (m := M) (J := J) (J₀ := J₀) («G» := G) (k := k)
          r₀ Sg P₀ ψ.toRingHom B direction side ⌈x⌉₊ tol Z₀ W ∧
        Sg.index = M ∧ FrequencyBudget Sg (ColumnMap N A').range index ∧
        (D₀:ℝ)^((1/2:ℝ)+2*α*power*(w₀:ℝ)) * (∏ t, ‖fun j => A' (enum j) t‖) ≤
          ((Sg ⊔ (ColumnMap N A').range).index : ℝ)) →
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
        (places : Finset (Ideal (𝓞 F))) (shift : Ideal (𝓞 F) → Fin n → ZMod N)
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
      let order := fun x : JetIndex d J₀ × G => (x.2.toAdd, (globalJetOrder G d J₀ x).2)
      ∀ raw : Ξ × (Fin power × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (Fin n) F),
      (∀ ψ : F →ₐ[K] ℂ, ∀ l : Ξ, boundedLetter M l.2 → ∀ f, towerLetter slot l = Sum.inl f → ∀ a : Fin power × β,
        ∃ (q : MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F) (cut : ℕ),
          (cut : ℝ) ≤ P * x^d₀ ∧ (q.totalDegree:ℝ) ≤ P * x^d₀ ∧
          simplexMass (MvPolynomial.map ψ.toRingHom q) ≤ (2:ℝ)^(P*x^d₀) ∧
          raw (l,a) = ((polyGridJet (jetIndices d J₀)
            (discLetter (flattenShift n) C label ((flattenShift n).symm (.inl ()))
              (Readout.shiftBlock (flattenShift n)) Δ q cut J₀)).map zeroSpecialize).submatrix order order) →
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
      let π := fun v => markMulEquiv (shift v)
      let tol := (2:ℝ)^(-3*P*x^T)
      ∀ (B' : Matrix (Fin w₀) (Fin power → Letter (Fin n)) ℤ) (hBA : B' * A' = 1)
      (hv : ∀ j, ‖v j‖ ≤ (2:ℝ)^(M^2))
      (hq : ∀ t, sideMultiplier (fun t => ‖v t‖) D₀ (2*α*power) (1/2) t ≤ M)
      (t₀ : Fin steps × Bool) {total r : ℕ} (cost : ℝ) (hr : 0 < r)
      (hsel : total = d^power*full.card) (hn : power*(3*2^power) ≤ stage)
      (hrT : (r:ℝ) ≤ 2*Real.exp cost)
      (hT : Real.exp cost ≤ (D₀:ℝ)^(((1/2:ℝ)/4)*(full.card:ℝ)))
      (hx : 0 < Fintype.card X₀) (hx₀ : Fintype.card X₀ ≤ 2^(stage/2)),
      let a := uniformActive (N^total) r V₀
      r*V₀^1000 ≤ N^total →
      Fintype.card X₀ = N^total * Fintype.card Y →
      a*r*Fintype.card Y ≤ 2^stage →
      (((waveIndices y).card*(power*(3*2^power))*(8*stage^500) : ℕ):ℝ) ≤ x^3 →
    ∀ (perm : Ideal (𝓞 F) → Equiv.Perm (JetIndex d J₀ × G))
      (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)
      (maskCorr : Matrix X₀ X₀ F)
      (lift : Ideal (𝓞 F) → Ξ × (Fin power × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)
      (hπ : ∀ v ∈ places, ∀ j b, perm v (j,b) = (j,π v b))
      {bad n₁ b₀ c r₁ degree : ℕ} {coeffMass : ℝ} (hpos : 0 < n₁)
      (hl : ∀ v ∈ places, ∀ i, (lift v i).rank ≤ bad + (1 - corr).rank)
      (hc : (1 - corr).rank * n₁ ≤ 2 * c * Fintype.card (JetIndex d J₀ × G))
      (hb : bad * n₁ ≤ Fintype.card (JetIndex d J₀ × G) * b₀)
      (hstage : 1 ≤ stage),
    let U := fun (v : Ideal (𝓞 F)) (i : Ξ × (Fin power × β)) => waveShear (perm v) (raw i) * (waveShear (perm v) corr).map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) + (lift v i).map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
    let masks := movingMaskPolynomial P₀ full M J J₀ (towerLetter slot) (movingBlocks P₀ full M J J₀ towerSign w χ ζ Q₀) maskCorr
    r₁ + (waveIndices y).card * (power * (3 * 2^power) * (1 - maskCorr).rank) ≤ Fintype.card X₀ / (4 * stage^500) →
    (waveIndices y).card * (power * (3 * 2^power) * (Fintype.card (Fin power × β) * (b₀ + 4*c))) *
      (4 * stage^500) ≤ n₁ →
    (∀ v ∈ places, ∀ (L₁ : List Ξ), L₁.length ≤ power * (3 * 2^power) → ∀ i j,
      let p := (L₁.map (masks (U v))).prod i j
      p.totalDegree ≤ degree ∧ ∀ τ : F →ₐ[ℚ] ℂ, ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤ coeffMass) →
    PhysicalModel places (fun v => masks (U v)) power degree coeffMass ∧
    ∀ v ∈ places, ∀ (node : Fin n → Fin size) (φ : F →ₐ[K] ℂ),
    OrbitFiber (m₂:=M) (fun l => (masks (U v) l).map (eval (fun i => ((node i).val : F))))
      φ.toRingHom (fun t l => (t,l)) Y (Fin a) (Fin r) stage r₁ y
      ((2:ℝ)^((M:ℝ)^(10:ℝ))) ((2:ℝ)^(P*x^(3*(10*z₀)+1)))
      ((2:ℝ)^(P*x^(2*(10*z₀+1)+1))) (tol+tol) := by
  intro e t f i hi base C hC m D h power hp α hα d₀ a₀ e₀ hd poly anchor ker Δ hΔ P₁ hP d
  rintro ⟨c,grid⟩
  filter_upwards [grid] with b hb
  intro T hT s C₀ z₀ hC₀ hz₀ hz hd'
  filter_upwards [hb T hT C₀ z₀ hC₀ hz₀, boxMovingModel h power d hp C₀ z₀ α hz hα hd' c T hT] with j rawGrid model
  intro M D₀ N x P J₀ β G k J stage y V₀ F _ _ _ steps _ _ _ places shift label hinj₀
  intro S₀ τ₀ ζ hζ h₀ idx slot χ₀ hinj hχ hpair w₀ hw hw₀ A' enum ha good prod size hsz Ξ order raw hraw
  intro r₀ w P₀ χ Q₀ P₂ full W₀ X₀ Y v π tol B' hBA hv hq t₀ total r cost hr hsel hn hrT hT' hx hx₀
  intro a hs₀ hcard hsize hscale
  have letters := model w₀ hw hw₀ (K:=F) (G:=G) («ι» := Fin power → Letter (Fin n)) (s:=steps) (V:=Fin n) A' enum P₀ B' hBA (L₀:=K) (size:=size)
    places (towerLetter slot) towerSign raw w χ ζ Q₀ π r₀ hv hq t₀ cost hr hsel hn hrT hT'
  have card := letters hx hx₀ hs₀
  have size_ok := card hcard hsize hscale
  have result := size_ok (fun v₀ _ node φ =>
    rawGrid label hinj₀ φ (shift v₀) J S₀ τ₀ ζ hζ h₀ idx slot χ₀ hinj hχ hpair A' enum ha good prod hsz node raw (hraw φ))
  intro perm corr maskCorr lift hπ bad n₁ b₀ c₁ r₁ degree coeffMass hpos hl hc hb hstage U masks hrank hdim hfamily
  have finish := result perm corr maskCorr lift hπ (degree:=degree) (coeffMass:=coeffMass) (r₁:=r₁)
    hpos hl hc hb hstage
  have changeRank {Y : Type} [Fintype Y] (A : Matrix Y Y F)
      {d₁ d₂ : DecidableEq Y} {a b c : ℕ}
      (hh : letI : DecidableEq Y := d₁
            r₁ + a * (b * (1 - A).rank) ≤ Fintype.card Y / c) :
      letI : DecidableEq Y := d₂
      r₁ + a * (b * (1 - A).rank) ≤ Fintype.card Y / c := by
    obtain rfl := Subsingleton.elim d₁ d₂
    exact hh
  have mass := finish (changeRank maskCorr hrank) hdim
  have changeMass {X : Type} [Fintype X] (letters : Ideal (𝓞 F) → Ξ → Matrix X X (MvPolynomial (Fin n) F))
      {d₁ d₂ : DecidableEq X}
      (hh : letI : DecidableEq X := d₁
            (∀ v ∈ places, ∀ (L₁ : List Ξ), L₁.length ≤ power * (3 * 2^power) → ∀ i j,
              let p := (L₁.map (letters v)).prod i j
              p.totalDegree ≤ degree ∧ ∀ τ : F →ₐ[ℚ] ℂ, ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤ coeffMass) →
            PhysicalModel places letters power degree coeffMass ∧
            ∀ v ∈ places, ∀ (node : Fin n → Fin size) (φ : F →ₐ[K] ℂ),
            OrbitFiber (m₂:=M) (fun l => (letters v l).map (eval (fun i => ((node i).val : F))))
              φ.toRingHom (fun t l => (t,l)) Y (Fin a) (Fin r) stage r₁ y
              ((2:ℝ)^((M:ℝ)^(10:ℝ))) ((2:ℝ)^(P*x^(3*(10*z₀)+1)))
              ((2:ℝ)^(P*x^(2*(10*z₀+1)+1))) (tol+tol)) :
      letI : DecidableEq X := d₂
      (∀ v ∈ places, ∀ (L₁ : List Ξ), L₁.length ≤ power * (3 * 2^power) → ∀ i j,
        let p := (L₁.map (letters v)).prod i j
        p.totalDegree ≤ degree ∧ ∀ τ : F →ₐ[ℚ] ℂ, ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤ coeffMass) →
      PhysicalModel places letters power degree coeffMass ∧
      ∀ v ∈ places, ∀ (node : Fin n → Fin size) (φ : F →ₐ[K] ℂ),
      OrbitFiber (m₂:=M) (fun l => (letters v l).map (eval (fun i => ((node i).val : F))))
        φ.toRingHom (fun t l => (t,l)) Y (Fin a) (Fin r) stage r₁ y
        ((2:ℝ)^((M:ℝ)^(10:ℝ))) ((2:ℝ)^(P*x^(3*(10*z₀)+1)))
        ((2:ℝ)^(P*x^(2*(10*z₀+1)+1))) (tol+tol) := by
    obtain rfl := Subsingleton.elim d₁ d₂
    exact hh
  exact changeMass (fun v => masks (U v)) mass hfamily
end Q484.Upper
#print axioms Q484.Upper.boxPhysicalModelOfGrid
