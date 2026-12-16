import Q484.Main.RetainedPolynomial
import Q484.Readout.PhysicalCircle
import Q484.Smooth.FourierDirection
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct Classical
namespace Q484.Main
open Q484.FourierCut Q484.Smooth Q484.Spread
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase Q484.Scales
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
set_option maxRecDepth 6000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]


/-- The same polynomial gives the Fourier truncation and the exact Taylor
coefficients at every retained conjugate grid point. -/
theorem polynomial_witness_grid
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n : ℕ} {σ : Type} [Fintype σ]
    : ∀ (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (params : E.parameters (Fin n)) (good : chartGood params)
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) (hi : f ⁻¹ᵁ U K i ≠ ⊥)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    {m D : ℕ → ℕ} (h : PaperScale m D) {power : ℕ} (hp : 2 ≤ power)
    {α : ℝ} (hα : 0 ≤ α) (D₀ d d₀ k : ℕ) (Q₀ F₀ : ℝ),
    let l := Fintype.card (Fin 1 × Letter (Fin n))
    let t := baseCoordinates ℂ params good
    let v := symbolDirections (shiftBasisMatrix (flattenShift n) e t u)
    ∀ᶠ b : ℕ in atTop, ∀ T : ℝ, 0 ≤ T → ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let N := m j ^ power
      let eta := 8 * (R ^ b)⁻¹
      let rho := (R ^ ((b : ℝ) + 1))⁻¹
      let P := precision α (m j) (D j)
      let P₀ := precision 0 (m j) (D j)
      let L₀ := F₀ * P₀
      let M := ⌈P₀ * R ^ ((d₀+1:ℕ):ℝ)⌉₊
      let H := ⌈P₀ * R ^ ((d₀+6:ℕ):ℝ)⌉₊
      let s := ((d₀+6:ℕ):ℝ) + 1
      let q := ⌈P * R ^ (s + T + (k : ℝ) + 70)⌉₊
      let L := ⌈P * R ^ (s + T + (k : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
      let z := gridGenerators (E := E) exp e t u C
      0 < N ∧ 0 < eta ∧ rho ≤ eta ∧ ∀ [NeZero N],
      ∃ (bad : Finset (FullGrid (Fin n) N)) (S : Set (Fin l → ℝ)),
        bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N) ∧
        (∀ x ∉ bad, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N x)) Sᶜ) ∧
        generatorBalls z S eta rho ((2 : ℝ)^⌈R^2⌉₊) ∧
        0 < L ∧ 0 < ⌊R⌋₊ ∧ L * ⌊R⌋₊ ^ 40 ≤ N ∧ L ≤ m j ^ 2 ∧
        ∀ {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra K F]
          [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω]
          [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
          (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
          (hinj : Function.Injective label)
          (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
          (hf : ∀ g : F ≃ₐ[K] F, g • (N • Q) = N • Q)
          (tube : ∀ (g : F ≃ₐ[K] F) (x : FullGrid (Fin n) N) (j₀ : Option (Fin n)) (w : Fin n → ℂ),
            restrictPoints E.total (embeddingArrow (conjugateEmbedding K F Ω g))
              (gridBlock Q label x j₀) + exp (t.symm w) =
            exp (t.symm (gridLog e t u (fullGridPerm label hinj ho Q hf g x) j₀ + w)))
          (g : F ≃ₐ[K] F) {Y : Type} {S₀ : Finset (Fin l → ℕ)}
          (order : Y ≃ FullGrid (Fin n) N × ↥S₀)
          (im : K) (δ : ℝ) (raw : Matrix Y Y F) (J : ℕ),
          let τ := (conjugateEmbedding K F Ω g).toRingHom
          let points := fun x => flattenOne n N (fullGridPerm label hinj ho Q hf g x)
          δ ≤ L₀ → J ≤ m j * ⌈R⌉₊ ^ (k+65) →
          polynomialRow C params good Q label ((flattenShift n).symm (.inl ()))
            (Q484.Readout.shiftBlock (flattenShift n)) order M D₀ d Q₀ im δ raw →
          ∃ (p : MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F)
            (a : FullGrid (Fin n) N → (Fin l → ℕ) → F),
            raw = shiftedJet S₀ order 1 a ∧
            retainedJets S eta L H q J v (conjugatePolynomial τ p z) ∧
            ∀ x, chartKeep C Q label x → 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (points x)) Sᶜ →
              ∀ k : Fin l → ℕ, (∑ i, k i) ≤ J →
                τ (a x k) = holoMultiDeriv v k (conjugatePolynomial τ p z)
                  (fun i => (Q484.FourierCut.gridPoint (points x) i : ℂ)) / ∏ i, ((k i).factorial : ℂ) := by
  intro e params good u f i hi base C hC m D h power hp α hα D₀ d d₀ k Q₀ F₀ l t v
  filter_upwards [retained_polynomial_grid hexp hs e t u f i hi C hC h hp hα D₀ d d₀ k Q₀ F₀ v] with b hb
  intro T hT
  filter_upwards [hb T hT] with j hj
  intro R N eta rho P P₀ L₀ M H s q L z
  obtain ⟨hn,he,hr,hg⟩ := hj
  refine ⟨hn,he,hr,?_⟩
  intro inst
  obtain ⟨bad,S,hcard,hsep,hbox,hL,hpos,hLn,hL₂,polys⟩ := hg
  refine ⟨bad,S,hcard,hsep,hbox,hL,hpos,hLn,hL₂,?_⟩
  intro F Ω _ _ _ _ _ _ _ _ _ Q label hinj ho hf tube g Y S₀ order im δ raw J τ points hδ hJ hw
  obtain ⟨p,a,heq,hret,rad,coords,hdir,hpos',h0,hsum⟩ :=
    polys Q label params good _ _ order im δ raw J τ hδ hJ hw
  refine ⟨p,a,heq,hret,?_⟩
  intro x hk hx k' _
  have hR : 0 < R := smoothR_pos _
  have hρ : 0 < rho := by unfold rho; positivity
  have hW : 1 ≤ (2:ℝ)^⌈R^2⌉₊ := one_le_pow₀ (by norm_num)
  symm
  refine physical_circle_jet exp e u C params good hexp Q label (conjugateEmbedding K F Ω g)
    p v _ _ rad coords hdir x (fullGridPerm label hinj ho Q hf g x) hk rfl
    (hpos' x τ) (h0 x hk τ) (a x) (hsum x τ) he hρ hW hx ?_
    (fourierDirection_mark e t u) (fourierDirection_lift e t u) hbox k'
  intro j₀
  simpa only [map_zero,add_zero] using tube g x j₀ (0 : Fin n → ℂ)

end Q484.Main
