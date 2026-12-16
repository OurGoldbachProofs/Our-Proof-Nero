import Q484.MovingCompare.OrbitGridUniform
import Q484.Main.PolynomialRow
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct Classical
namespace Q484.Main
open Q484.FourierCut Q484.Smooth Q484.Spread
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase Q484.Scales
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]


/-- Once the analytic region is chosen, every row presentation on this
grid may use the same truncation, including presentations with distinct radii. -/
theorem retained_polynomial_grid
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n : ℕ} {σ : Type} [Fintype σ]
    : ∀ (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) (hi : f ⁻¹ᵁ U K i ≠ ⊥)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    {m D : ℕ → ℕ} (h : PaperScale m D) {power : ℕ} (hp : 2 ≤ power)
    {α : ℝ} (hα : 0 ≤ α) (D₀ d d₀ k : ℕ) (Q₀ F₀ : ℝ),
    let l := Fintype.card (Fin 1 × Letter (Fin n))
    ∀ (v : Fin l → Fin l → ℂ), ∀ᶠ b : ℕ in atTop, ∀ T : ℝ, 0 ≤ T → ∀ᶠ j in atTop,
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
        ∀ {F : Type} [Field F] [NumberField F] [Algebra K F]
          (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
          (params : E.parameters (Fin n)) (good : chartGood params)
          (i₀ : Fin l) (idx : Option (Fin n) → Fin n ↪ Fin l)
          {Y : Type} {S₀ : Finset (Fin l → ℕ)} (order : Y ≃ FullGrid (Fin n) N × ↥S₀)
          (im : K) (δ : ℝ) (raw : Matrix Y Y F) (J : ℕ) (ψ : F →+* ℂ),
          δ ≤ L₀ → J ≤ m j * ⌈R⌉₊ ^ (k+65) →
          polynomialRow C params good Q label i₀ idx order M D₀ d Q₀ im δ raw →
          ∃ (p : MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F)
            (a : FullGrid (Fin n) N → (Fin l → ℕ) → F),
            raw = shiftedJet S₀ order 1 a ∧
            retainedJets S eta L H q J v (conjugatePolynomial ψ p z) ∧
          ∃ (rad : FullGrid (Fin n) N → (F →+* ℂ) → ℝ)
            (coords : FullGrid (Fin n) N → (F →+* ℂ) → (Fin l → ℂ) → Unit ⊕ (Option (Fin n) × σ) → ℂ),
            gridDirections (E := E) C params good Q label idx rad coords ∧
            (∀ x τ, 0 < rad x τ) ∧
            (∀ x, chartKeep C Q label x → ∀ τ w, (∀ i, ‖w i‖ = 1) →
              coords x τ w (.inl ()) = (x.1.val : ℂ) / N + (rad x τ : ℂ) * w i₀) ∧
            ∀ x (τ : F →+* ℂ) (w : Fin l → ℂ), (∀ i, ‖w i‖ = 1) →
              HasSum (fun k => τ (a x k) * (rad x τ : ℂ) ^ (∑ i, k i) * ∏ i, w i ^ k i)
                (MvPolynomial.eval (coords x τ w) (MvPolynomial.map τ p)) := by
  intro e t u f i hi base C hC m D h power hp α hα D₀ d d₀ k Q₀ F₀ l v
  filter_upwards [orbit_grid_truncation_uniform hexp hs e t u f i hi C hC h hp hα D₀ d d₀ k Q₀ F₀ v] with b hb
  intro T hT
  filter_upwards [hb T hT] with j hj
  intro R N eta rho P P₀ L₀ M H s q L z
  obtain ⟨hn,he,hr,hg⟩ := hj
  refine ⟨hn,he,hr,?_⟩
  intro inst
  obtain ⟨bad,S,hcard,hsep,hbox,hL,hpos,hLn,hL₂,polys⟩ := hg
  refine ⟨bad,S,hcard,hsep,hbox,hL,hpos,hLn,hL₂,?_⟩
  intro F _ _ _ Q label params good i₀ idx Y S₀ order im δ raw J ψ hδ hJ hw
  obtain ⟨bits,rad,hpos,coords,hdir,_,h0,_,a,p,heq,hd,hcoeff,_,hsum⟩ := hw
  exact ⟨p,a,heq,polys p ψ bits J δ hJ hδ hd hcoeff,rad,coords,hdir,hpos,h0,hsum⟩

end Q484.Main
