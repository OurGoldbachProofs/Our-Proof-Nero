import Q484.FourierCut.GridThickening
import Q484.MovingCompare.OrbitJetEnvelope
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.FourierCut
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase Q484.Scales
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]

theorem orbit_grid_truncation_uniform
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
      let deg := ((n+1) * (D₀ + d + 2) + 2) * (M + 1)
      let B := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M)
      let H := ⌈P₀ * R ^ ((d₀+6:ℕ):ℝ)⌉₊
      let s := ((d₀+6:ℕ):ℝ) + 1
      let q := ⌈P * R ^ (s + T + (k : ℝ) + 70)⌉₊
      let L := ⌈P * R ^ (s + T + (k : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
      let z := gridGenerators (E := E) exp e t u C
      0 < N ∧ 0 < eta ∧ rho ≤ eta ∧ ∀ [NeZero N],
      ∃ (bad : Finset (FullGrid (Fin n) N)) (S : Set (Fin l → ℝ)),
        bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N) ∧
        (∀ x ∉ bad, 3 * eta ≤ Metric.infDist (gridPoint (flattenOne n N x)) Sᶜ) ∧
        generatorBalls z S eta rho ((2 : ℝ)^⌈R^2⌉₊) ∧
        0 < L ∧ 0 < ⌊R⌋₊ ∧ L * ⌊R⌋₊ ^ 40 ≤ N ∧ L ≤ m j ^ 2 ∧
        ∀ {F : Type} [Field F] (p : MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F)
          (ψ : F →+* ℂ) (bits J : ℕ) (r : ℝ), J ≤ m j * ⌈R⌉₊ ^ (k+65) → r ≤ L₀ →
          p.totalDegree ≤ deg →
          (∀ (τ : F →+* ℂ) i, ‖τ (p.coeff i)‖ ≤ B * Real.exp r + 2 / (2 : ℝ)^bits) →
          retainedJets S eta L H q J v (conjugatePolynomial ψ p z) := by
  intro e t u f i hi base C hC m D h power hp α hα D₀ d d₀ k Q₀ F₀ l v
  filter_upwards [grid_thickening hexp hs e t u f i hi C hC h hp] with b hb
  intro T hT
  filter_upwards [hb,orbit_jet_envelope h hp hα hT n D₀ d d₀ k b Q₀ F₀ v
    (Unit ⊕ (Option (Fin n) × σ))] with j hj hjet
  intro R N eta rho P P₀ L₀ M deg B H s q L z
  obtain ⟨hn,he,hr,hg⟩ := hj
  refine ⟨hn,he,hr,?_⟩
  intro inst
  obtain ⟨bad,S,hcard,hsep,hbox,hz⟩ := hg
  exact ⟨bad,S,hcard,hsep,hz,hjet eta S z he hr hbox hz⟩

end Q484.FourierCut


