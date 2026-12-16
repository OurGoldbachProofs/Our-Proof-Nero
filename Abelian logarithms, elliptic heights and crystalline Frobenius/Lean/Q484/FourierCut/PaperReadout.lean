import Q484.FourierCut.ScaledReadout
import Q484.FourierCut.MassScale
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.FourierCut
open UnitAddTorus Q484.Tubes Q484.Projection.ProjectiveChart Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : VectorExtension A} {σ : Type} [Fintype σ]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open Filter Q484.Scales
theorem paper_translated_readout
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n g : ℕ} {m : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (inc : ∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    (e : A.variety.left ⟶ space (Fin m) K) (i : Fin m) (hi : e ⁻¹ᵁ U K i ≠ ⊥)
    (b : fieldRows E.total ℂ) (C : RegularChart E.total E.origin σ) (hC : (E.projection.left ≫ e) ⁻¹ᵁ U K i ≤ C.U)

    {m₀ D₀ : ℕ → ℕ} (hscale : PaperScale m₀ D₀)
    (degreeBase slope phaseDegree q : ℕ) {a α : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α) {l : ℕ} (hl : 2 ≤ l)
    (v : Fin (g+1) → Fin (g+1) → ℂ) :
    ∃ u : ℝ, 0 ≤ u ∧ ∀ᶠ n₀ in atTop,
      let x := smoothR (m₀ n₀)
      let targetSize := precision a (m₀ n₀) (D₀ n₀)
      let N := m₀ n₀ ^ l
      let R := ⌊x⌋₊
      let margin := (x ^ u)⁻¹
      let w := ⌈x ^ 2⌉₊
      let M := ⌈(m₀ n₀ : ℝ) * x ^ α⌉₊
      let deg := degreeBase + slope * (M+1) + 1 + 1 + M*phaseDegree
      let s := α + 2 + 3
      let bits := ⌈targetSize * x ^ (s + 3)⌉₊
      let L := ⌈targetSize * x ^ (s + 3 + (u+1) + 1)⌉₊
      let pole := fun _ : Fin 1 => {y | projectiveNorm (projectPoint E e (b + label exp basis comparison y)) i < margin}
      ∃ D : ℕ, (siteBad N D margin pole).card * R ^ 40 ≤ Fintype.card (Fin (g+1) → Fin N) ∧
      ∀ (τ : K →+* ℂ) (f : MvPolynomial σ K) (P H Q Z : ℝ),
        conjugateControl f deg M P H Q Z →
        ∀ (p h r J : ℕ), 0 ≤ P → 0 ≤ H → 0 ≤ Q →
        P ≤ 2^p → H ≤ 2^h → Q ≤ 2^q → Z ≤ (r : ℝ) →
        p ≤ M → h ≤ M → r ≤ M →
        (J : ℝ) ≤ targetSize →
        0 < L ∧ 0 < R ∧ L * R ^ 40 ≤ N ∧ L ≤ m₀ n₀ ^ 2 ∧
        ∃ G : C(UnitAddTorus (Fin (g+1)), ℂ),
          (∀ u, ‖mFourierCoeff G u‖ ≤ (2 : ℝ)^massBits (Fintype.card σ) deg M p h q r w) ∧
          ∀ x ∉ siteBad N D margin pole, ∀ l : Fin (g+1) → ℕ, (∑ j, l j) ≤ J →
            ‖holoMultiDeriv v l (conjugatePolynomial τ f
              (chartCoordinates (E := E) exp t C b (periodChartMap (exp := exp) t basis comparison)))
              (fun j => (gridPoint x j : ℂ)) / (∏ j, ((l j).factorial : ℂ)) -
              (∑ u ∈ retainedModes (g+1) L, mFourierCoeff G u * realPhase (gridPoint x) u *
                ∏ j, complexSymbol v axisFrequency u j ^ l j / ((l j).factorial : ℂ))‖ ≤
              (1 / 2 : ℝ) ^ bits := by


  obtain ⟨u,hu,he⟩ := scaled_translated_readout hexp hs t basis comparison inc e i hi b C hC
    hscale ha (show 0 ≤ α + 2 + 3 by positivity) hl v
  refine ⟨u,hu,?_⟩
  filter_upwards [he, paper_mass_scale hscale ha hα (show 0 ≤ (2 : ℝ) by norm_num)
    (Fintype.card σ) degreeBase slope phaseDegree q] with n₀ hr hm
  intro x targetSize N R margin w M deg s bits L pole
  obtain ⟨D,hbad,hread⟩ := hr
  refine ⟨D,hbad,?_⟩
  intro τ f P H Q Z hf p h r J hP hH hQ bp bh bq br hp hh hr' hj
  have hw : w ≤ ⌈x ^ (2 : ℝ)⌉₊ := by rw [Real.rpow_two]
  exact hread τ f deg M P H Q Z hf p h q r J hP hH hQ bp bh bq br
    (hm p h r w hp hh hr' hw) hj

end Q484.FourierCut

