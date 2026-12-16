import Q484.FourierCut.TranslatedReadout
import Q484.FourierCut.DirectionBudget
import Q484.FourierCut.SiteBudget
import Q484.FourierCut.PoleScale
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.FourierCut
open UnitAddTorus Q484.Tubes Q484.Projection.ProjectiveChart Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : VectorExtension A} {σ : Type} [Fintype σ]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open Filter Q484.Scales
theorem scaled_translated_readout
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n g : ℕ} {m : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (inc : ∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    (e : A.variety.left ⟶ space (Fin m) K) (i : Fin m) (hi : e ⁻¹ᵁ U K i ≠ ⊥)
    (b : fieldRows E.total ℂ) (C : RegularChart E.total E.origin σ) (hC : (E.projection.left ≫ e) ⁻¹ᵁ U K i ≤ C.U)

    {m₀ D₀ : ℕ → ℕ} (hscale : PaperScale m₀ D₀)
    {a s : ℝ} (ha : 0 ≤ a) (hs' : 0 ≤ s) {l : ℕ} (hl : 2 ≤ l)
    (v : Fin (g+1) → Fin (g+1) → ℂ) :
    ∃ u : ℝ, 0 ≤ u ∧ ∀ᶠ n₀ in atTop,
      let x := smoothR (m₀ n₀)
      let targetSize := precision a (m₀ n₀) (D₀ n₀)
      let N := m₀ n₀ ^ l
      let R := ⌊x⌋₊
      let margin := (x ^ u)⁻¹
      let w := ⌈x ^ 2⌉₊
      let bits := ⌈targetSize * x ^ (s + 3)⌉₊
      let L := ⌈targetSize * x ^ (s + 3 + (u+1) + 1)⌉₊
      let pole := fun _ : Fin 1 => {y | projectiveNorm (projectPoint E e (b + label exp basis comparison y)) i < margin}
      ∃ D : ℕ, (siteBad N D margin pole).card * R ^ 40 ≤ Fintype.card (Fin (g+1) → Fin N) ∧
      ∀ (τ : K →+* ℂ) (f : MvPolynomial σ K) (deg M : ℕ) (P H Q Z : ℝ),
        conjugateControl f deg M P H Q Z →
        ∀ (p h q r J : ℕ), 0 ≤ P → 0 ≤ H → 0 ≤ Q →
        P ≤ 2^p → H ≤ 2^h → Q ≤ 2^q → Z ≤ (r : ℝ) →
        (massBits (Fintype.card σ) deg M p h q r w : ℝ) ≤ targetSize * x ^ s →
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

  obtain ⟨c,T,B,k,hc,hT,hB,hsite⟩ := translated_readout hexp hs t basis comparison inc e i hi b C hC
  obtain ⟨u,hu,hgrid⟩ := site_budget hscale g l (by omega) c T hc
  refine ⟨u,hu,?_⟩
  filter_upwards [hgrid, pole_scale_bound hscale hB hu k, fixed_direction_budget hscale v,
    chart_scale hscale ha hs' (show 0 ≤ u+1 by positivity) hl (g+1) 1] with n₀ hg hp hv hcut
  intro x targetSize N R margin w bits L pole
  obtain ⟨W,D,hn,hw,ht,hsmall,hmesh,hm,hle,hδ,hwidth,hcap,hsc⟩ := hg
  obtain ⟨hbad,hread⟩ := hsite N W D R margin margin hn hw ht hsmall hmesh hm hle hδ hwidth hcap hsc
  refine ⟨D,hbad,?_⟩
  intro τ f deg M P H Q Z hf p h q r J hP hH hQ bp bh bq br hmass hj
  obtain ⟨A₀,hA,hupper,hpi,hdir⟩ := hv
  obtain ⟨hmargin,hρ,hW⟩ := hp
  obtain ⟨hL,hR,hN,hM,hfreq,hcost,_,hd⟩ := hcut
    (massBits (Fintype.card σ) deg M p h q r w) J A₀ margin (margin / (2 * B))
    hmass hj hA hupper hmargin hρ
  exact ⟨hL,hR,hN,hM,hread τ f deg M P H Q Z hf p h q r w L bits J A₀ v
    hP hH hQ bp bh bq br hW hL hA hfreq hcost hd hpi hdir⟩

end Q484.FourierCut

