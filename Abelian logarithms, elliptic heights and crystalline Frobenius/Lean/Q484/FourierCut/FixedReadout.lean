import Q484.FourierCut.PaperReadout
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.FourierCut
open UnitAddTorus Q484.Tubes Q484.Projection.ProjectiveChart Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : VectorExtension A} {σ : Type} [Fintype σ]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open Filter Q484.Scales
theorem fixed_chart_readout
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n g : ℕ} {m : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (inc : ∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    (e : A.variety.left ⟶ space (Fin m) K) (i : Fin m) (hi : e ⁻¹ᵁ U K i ≠ ⊥)
    (b : fieldRows E.total ℂ) (C : RegularChart E.total E.origin σ) (hC : (E.projection.left ≫ e) ⁻¹ᵁ U K i ≤ C.U)

    {m₀ D₀ : ℕ → ℕ} (hscale : PaperScale m₀ D₀)
    (degreeBase slope phaseDegree : ℕ) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) {a α : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α) {l : ℕ} (hl : 2 ≤ l)
    (v : Fin (g+1) → Fin (g+1) → ℂ) :
    ∃ (q : ℕ) (u : ℝ), 0 ≤ u ∧ ∀ᶠ n₀ in atTop,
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
      ∀ (τ : K →+* ℂ) (f : MvPolynomial σ K) (H Z : ℝ),
        conjugateControl f deg M P H Q Z →
        ∀ (J : ℕ), 0 ≤ H →
        H ≤ 2^M → Z ≤ (M : ℝ) →

        (J : ℝ) ≤ targetSize →
        0 < L ∧ 0 < R ∧ L * R ^ 40 ≤ N ∧ L ≤ m₀ n₀ ^ 2 ∧
        ∃ G : C(UnitAddTorus (Fin (g+1)), ℂ),
          (∀ u, ‖mFourierCoeff G u‖ ≤ (2 : ℝ)^massBits (Fintype.card σ) deg M M M q M w) ∧
          ∀ x ∉ siteBad N D margin pole, ∀ l : Fin (g+1) → ℕ, (∑ j, l j) ≤ J →
            ‖holoMultiDeriv v l (conjugatePolynomial τ f
              (chartCoordinates (E := E) exp t C b (periodChartMap (exp := exp) t basis comparison)))
              (fun j => (gridPoint x j : ℂ)) / (∏ j, ((l j).factorial : ℂ)) -
              (∑ u ∈ retainedModes (g+1) L, mFourierCoeff G u * realPhase (gridPoint x) u *
                ∏ j, complexSymbol v axisFrequency u j ^ l j / ((l j).factorial : ℂ))‖ ≤
              (1 / 2 : ℝ) ^ bits := by



  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt Q (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt P (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨u,hu,hr⟩ := paper_translated_readout hexp hs t basis comparison inc e i hi b C hC
    hscale degreeBase slope phaseDegree q ha hα hl v
  refine ⟨q,u,hu,?_⟩
  filter_upwards [hr, hscale.m_top.eventually (eventually_ge_atTop p),
    (smooth_top.comp hscale.m_top).eventually (eventually_ge_atTop 1)] with n₀ hh hm hx
  intro x targetSize N R margin w M deg s bits L pole
  obtain ⟨D,hbad,hread⟩ := hh
  have hpM : p ≤ M := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (Nat.cast_le.mpr hm).trans ((le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hx hα)).trans (Nat.le_ceil _))
  refine ⟨D,hbad,?_⟩
  intro τ f H Z hf J hH bh br hj
  exact hread τ f P H Q Z hf M M M J hP hH hQ
    (hp.le.trans (pow_le_pow_right₀ (by norm_num) hpM)) bh hq.le br le_rfl le_rfl le_rfl hj

end Q484.FourierCut
