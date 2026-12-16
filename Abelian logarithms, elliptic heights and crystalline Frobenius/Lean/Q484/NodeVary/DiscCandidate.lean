import Q484.NodeVary.CandidateGrid
import Q484.Upper.BoxDiscRaw
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.NodeVary
open Q484.Upper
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

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4000000
open Q484.Stopping Q484.General Q484.Criterion Q484.Tensor Q484.Compression Q484.Corners
theorem discCandidate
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
        (π : G ≃* G) (hπ : π = markMulEquiv shift)
        (χ₀ : G → G →* Fˣ) (hinj : Function.Injective χ₀) (hχ : ∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b)
        (hpair : ∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
            (u : Fin d → ℤ) (y : G),
          τ₀ (globalShiftChar χ₀ (fun x => (shiftQ (flattenShift n) N x).toAdd) hq
            (fun j => (u j : ZMod N)) y : F) = Complex.exp (2 * Real.pi * Complex.I *
              (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) u)
                (shiftFreq (shiftBaseFreq (flattenShift n)) u) y.toAdd).val / N))
        {w₀ : ℕ} (A' : Matrix (Fin power → Letter (Fin n)) (Fin w₀) ℤ)
        (enum : Fin (d^power) ≃ (Fin power → Letter (Fin n)))
        (B' : Matrix (Fin w₀) (Fin power → Letter (Fin n)) ℤ)
        (hw : 0 < w₀) (hdim : w₀ ≤ d^power) (hBA : B' * A' = 1)
        (ha : ∀ size : ℕ, size ≤ M ^ a₀ → ∀ x : Option (Fin n → Fin size), ∃ c : Fin w₀ → ℂ,
          ‖Q484.Criterion.gridJet power (2*Real.pi*Complex.I) (scaledPeriod e t (2*Real.pi*Complex.I)) poly anchor x -
            (fun g => ∑ r, (A' g r : ℂ) * c r)‖ ≤ ((2:ℝ)^(M^4))⁻¹ ∧
            ∀ r, ‖c r‖ ≤ (M:ℝ)^e₀)
        (hS : S₀.index = M)
        (prod : ∀ g : CoordinateAut (Fin power → Letter (Fin n)) N,
          (D₀:ℝ)^((1/2:ℝ)+2*α*power*(w₀:ℝ)) * (∏ t, ‖fun j => A' (enum j) t‖) ≤
          ((S₀.map g.toAddEquiv.toAddMonoidHom ⊔ (ColumnMap N A').range).index : ℝ))
        {size : ℕ} (hsz : size ≤ M^a₀) (node : Fin n → Fin size),
      let Ξ := T₀ × ((Fin power → ℤ) ⊕ Finset (Fin power))
      let idx₀ := globalJetOrder (FullGrid (Fin n) N) d J₀
      let Letters := BoundedAlphabet (T₀ × (Fin power × β)) power M
      ∀ (q : Letters → MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F) (cut : ℕ),
        (cut:ℝ) ≤ P*x^d₀ → (∀ u, ((q u).totalDegree:ℝ) ≤ P*x^d₀) →
        (∀ u, simplexMass (MvPolynomial.map ψ.toRingHom (q u)) ≤ (2:ℝ)^(P*x^d₀)) →
      let raw₀ := fun u => shiftedJet (jetIndices d J₀) idx₀ 1
        (fun g j => zeroSpecialize (discLetter (flattenShift n) C label ((flattenShift n).symm (.inl ()))
          (Readout.shiftBlock (flattenShift n)) Δ (q u) cut J₀ g j))
      let raw : Ξ × (Fin power × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (Fin n) F) := boundedExtension M (fun _ : Unit => raw₀) ()
      let r₀ := targetWord power (flattenShift n)
      let z := fun i => ((node i).val : F)
      let Z := fun l => (raw l).map (MvPolynomial.eval z)
      let w := (movingDirection β (jetCoefficients F power anchor poly ∘ r₀)).map (MvPolynomial.eval z)
      let P₀ := allowedLabels β (S₀.map (targetEquiv N r₀).toAddMonoidHom : Set _)
      let χ := fun _ : Fin power × β => fun i => (χ₀ i).comp π.symm.toMonoidHom
      let Q₀ := fun _ : Fin power × β => fun x : G => (shiftQ (flattenShift n) N x).toAdd
      let full := collapsedFull ↥((fullSelectionIndices (Fin power) (β × Fin d))ᶜ) (Fin power → β)
      let Z₀ := letterBlocks P₀ full M J J₀ (fun l : Ξ => l.2) towerSign Z w χ ζ Q₀
      let tol := (2:ℝ)^(-3*P*x^T)
      ∃ (IndexType : Type) (inst : Fintype IndexType),
      letI := inst
      ∃ (w₀ : ℕ) (A' : Matrix IndexType (Fin w₀) ℤ) (enum : Fin (d^power) ≃ IndexType)
        (B' : Matrix (Fin w₀) IndexType ℤ) (r₀ : (Fin power → Fin d) ≃ IndexType)
        (Sg : AddSubgroup (IndexType → ZMod N)) (B L : Fin power → Matrix (Fin d) (Fin d) ℂ)
        (direction : (Fin power → Fin d) → ℂ) (u : Fin w₀ → ℂ) (W : ℝ),
        0 < w₀ ∧ w₀ ≤ d^power ∧ B' * A' = 1 ∧
        (∀ g, ‖direction g‖ ≤ (M:ℝ)^c) ∧
        (∀ t, L t * B t = 1) ∧ (∀ t i j, ‖B t i j‖ ≤ (M:ℝ)^c) ∧
        (∀ t i j, ‖L t i j‖ ≤ (M:ℝ)^c) ∧ (∀ t, ‖u t‖ ≤ (2:ℝ)^(M^2)) ∧
        (∀ g, ‖globalFullTransform B direction g - ∑ t, (A' (r₀ g) t : ℂ)*u t‖ ≤ ((2:ℝ)^(M^4))⁻¹) ∧
        W ≤ 2^(P*x^(10*z₀)) ∧
        BoxSharpStageInput (sharpδ := (2:ℝ)^(-4*P*x^T)) (Pwide := P) (m := M) (J := J) (J₀ := J₀) («G» := G) (k := k)
          r₀ Sg P₀ ψ.toRingHom B direction side ⌈x⌉₊ tol Z₀ W ∧
        Sg.index = M ∧
        (D₀:ℝ)^((1/2:ℝ)+2*α*power*(w₀:ℝ)) * (∏ t, ‖fun j => A' (enum j) t‖) ≤
          ((Sg ⊔ (ColumnMap N A').range).index : ℝ) := by
  intro e t f i hi base C hC m D h power hp α hα d₀ a₀ e₀ hd poly anchor ker Δ hΔ P₁ hP d
  obtain ⟨c,grid⟩ := candidateGrid hexp hs e t f i hi C hC h hp hα d₀ a₀ e₀ hd poly anchor ker Δ hΔ P₁ hP
  refine ⟨c,?_⟩
  filter_upwards [grid] with b hb
  intro T hT s C₀ z₀ hC₀ hz₀
  filter_upwards [hb T hT C₀ z₀ hC₀ hz₀] with j run
  intro M D₀ N x P side J₀ β G F T₀ _ _ _ k _ _ label hinj₀ ψ shift J S₀ τ₀ ζ hζ h₀ idx π hπ χ₀ hinj hχ hpair
  intro w₀ A' enum B' hw hdim hBA ha hS prod size hsz node Ξ idx₀ Letters q cut hcut hdeg hmass raw₀ raw
  refine run (F:=F) (T₀:=T₀) (k:=k) label hinj₀ ψ shift J S₀ τ₀ ζ hζ h₀ idx π hπ χ₀ hinj hχ hpair A' enum B' hw hdim hBA ha hS prod hsz node raw ?_
  intro l hl hf a'
  let u : Letters := ((l.1,a'),⟨l.2,hl⟩)
  refine ⟨q u,cut,hcut,hdeg u,hmass u,?_⟩
  have hw' := boundedExtension_apply M (fun _ : Unit => raw₀) () l.1 l.2 a' hl
  exact hw'.trans (boxDiscRaw J₀ (discLetter (flattenShift n) C label ((flattenShift n).symm (.inl ()))
    (Readout.shiftBlock (flattenShift n)) Δ (q u) cut J₀))
end Q484.NodeVary
#print axioms Q484.NodeVary.discCandidate
