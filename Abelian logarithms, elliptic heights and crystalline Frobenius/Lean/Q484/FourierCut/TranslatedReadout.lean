import Q484.FourierCut.TranslatedRows
import Q484.FourierCut.ProjectiveSites
import Q484.FourierCut.Tensor
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.FourierCut
open UnitAddTorus Q484.Tubes Q484.Projection.ProjectiveChart Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : VectorExtension A} {σ : Type} [Fintype σ]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem translated_sites
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n g : ℕ} {m : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (inc : ∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    (e : A.variety.left ⟶ space (Fin m) K) (i : Fin m) (hi : e ⁻¹ᵁ U K i ≠ ⊥)
    (b : fieldRows E.total ℂ) (C : RegularChart E.total E.origin σ) (hC : (E.projection.left ≫ e) ⁻¹ᵁ U K i ≤ C.U) :
    ∃ (c T B : ℝ) (k : ℕ), 0 < c ∧ 0 ≤ T ∧ 1 ≤ B ∧
    ∀ (N W D R : ℕ) (margin δ : ℝ), 0 < N → 1 ≤ (W : ℝ) → T ≤ W →
      8 * margin ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * margin → 0 < margin → margin ≤ 1 → 0 < δ →
      (δ + 3 * margin) * N ≤ D → D * W ^ 40 ≤ N → (2 * (g+1) + 1) * R ^ 40 ≤ W ^ 40 →
      let pole := fun _ : Fin 1 => {x | projectiveNorm (projectPoint E e (b + label exp basis comparison x)) i < margin}
      0 < margin / (2 * B) ∧ 1 ≤ B * (margin ^ k)⁻¹ ∧
      generatorBalls (chartCoordinates (E := E) exp t C b (periodChartMap (exp := exp) t basis comparison))
        (siteDomain δ pole) margin (margin / (2 * B)) (B * (margin ^ k)⁻¹) ∧
      (siteBad N D margin pole).card * R ^ 40 ≤ Fintype.card (Fin (g+1) → Fin N) ∧
      (∀ x ∉ siteBad N D margin pole, 3 * margin ≤ Metric.infDist (gridPoint x) (siteDomain δ pole)ᶜ) ∧
      (∀ y ∈ siteDomain δ pole, ∀ j, δ ≤ y j ∧ y j ≤ 1 - δ) := by
  let M := periodChartMap (exp := exp) t basis comparison
  have he (x : Fin (g+1) → ℝ) :
      b + exp (t.symm (M (fun j => (x j : ℂ)))) =
        b + label exp basis comparison x := by
    apply congrArg (b + ·)
    change exp (t.symm (t (∑ j, (x j : ℂ) • comparison (1 ⊗ₜ[ℤ] basis j)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  obtain ⟨c,T,hc,hT,ht⟩ := translated_siteTube_count hexp hs t basis comparison inc e i hi b
  obtain ⟨B,k,hB,hb⟩ := projective_chart_balls hexp t b M (Nat.succ_pos g)
    (E.projection.left ≫ e) i C hC
  refine ⟨c,T,B,k,hc,hT,hB,?_⟩
  intro N W D R margin δ hn hw htW hsmall hmesh hmargin hle hδ hwidth hcap hscale pole
  obtain ⟨hr,hk,hg⟩ := hb δ margin hδ hmargin hle
  refine ⟨hr,hk,?_,site_geometry pole (Nat.succ_pos g) hn hδ hwidth hcap hscale
    (fun _ => ht N W margin hn hw htW hsmall hmesh)⟩
  simp only [he] at hg
  exact hg

theorem translated_readout
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n g : ℕ} {m : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (inc : ∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    (e : A.variety.left ⟶ space (Fin m) K) (i : Fin m) (hi : e ⁻¹ᵁ U K i ≠ ⊥)
    (b : fieldRows E.total ℂ) (C : RegularChart E.total E.origin σ) (hC : (E.projection.left ≫ e) ⁻¹ᵁ U K i ≤ C.U) :
    ∃ (c T B : ℝ) (k : ℕ), 0 < c ∧ 0 ≤ T ∧ 1 ≤ B ∧
    ∀ (N W D R : ℕ) (margin δ : ℝ), 0 < N → 1 ≤ (W : ℝ) → T ≤ W →
      8 * margin ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * margin → 0 < margin → margin ≤ 1 → 0 < δ →
      (δ + 3 * margin) * N ≤ D → D * W ^ 40 ≤ N → (2 * (g+1) + 1) * R ^ 40 ≤ W ^ 40 →
      let pole := fun _ : Fin 1 => {x | projectiveNorm (projectPoint E e (b + label exp basis comparison x)) i < margin}
      (siteBad N D margin pole).card * R ^ 40 ≤ Fintype.card (Fin (g+1) → Fin N) ∧
      ∀ (τ : K →+* ℂ) (f : MvPolynomial σ K) (deg M : ℕ) (P H Q Z : ℝ),
        conjugateControl f deg M P H Q Z →
        ∀ (p h q r w L bits J : ℕ) (A₀ : ℝ) (v : Fin (g+1) → Fin (g+1) → ℂ),
        0 ≤ P → 0 ≤ H → 0 ≤ Q → P ≤ 2^p → H ≤ 2^h → Q ≤ 2^q → Z ≤ (r : ℝ) →
        B * (margin ^ k)⁻¹ ≤ 2^w → 0 < L → 1 ≤ A₀ →
        8 * ((bits : ℝ) / (margin / (2 * B)) + 2 * bits / margin) ≤ L →
        (2 : ℝ)^massBits (Fintype.card σ) deg M p h q r w *
          (A₀ * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ (g+1) ≤ 2 ^ bits →
        J + (g+1) < bits → 2 * Real.pi ≤ A₀ →
        (∀ l, (∑ j, ‖v l j‖) * (2 * Real.pi) ≤ A₀) →
        ∃ G : C(UnitAddTorus (Fin (g+1)), ℂ),
          (∀ u, ‖mFourierCoeff G u‖ ≤ (2 : ℝ)^massBits (Fintype.card σ) deg M p h q r w) ∧
          ∀ x ∉ siteBad N D margin pole, ∀ l : Fin (g+1) → ℕ, (∑ j, l j) ≤ J →
            ‖holoMultiDeriv v l (conjugatePolynomial τ f
              (chartCoordinates (E := E) exp t C b (periodChartMap (exp := exp) t basis comparison)))
              (fun j => (gridPoint x j : ℂ)) / (∏ j, ((l j).factorial : ℂ)) -
              (∑ u ∈ retainedModes (g+1) L, mFourierCoeff G u * realPhase (gridPoint x) u *
                ∏ j, complexSymbol v axisFrequency u j ^ l j / ((l j).factorial : ℂ))‖ ≤
              (1 / 2 : ℝ) ^ bits := by
  obtain ⟨c,T,B,k,hc,hT,hB,hsite⟩ := translated_sites hexp hs t basis comparison inc e i hi b C hC
  refine ⟨c,T,B,k,hc,hT,hB,?_⟩
  intro N W D R margin δ hn hw htW hsmall hmesh hm hle hδ hwidth hcap hscale pole
  obtain ⟨hr,hk,hg,hbad,hpoint,hu⟩ := hsite N W D R margin δ hn hw htW hsmall hmesh hm hle
    hδ hwidth hcap hscale
  refine ⟨hbad, ?_⟩
  intro τ f deg M P H Q Z hf p h q r w L bits J A₀ v hp hh hq bp bh bq br bw hl ha cut cost hj hpi hv
  obtain ⟨G,hcoeff,herr⟩ := hf τ _ p h q r w L bits J A₀ margin _ δ _ _ _ v
    hp hh hq hk bp bh bq br bw hg hm hr hδ hu hl ha cut cost hj hpi hv
  exact ⟨G,hcoeff,fun x hx => herr (gridPoint x) (hpoint x hx)⟩

end Q484.FourierCut


