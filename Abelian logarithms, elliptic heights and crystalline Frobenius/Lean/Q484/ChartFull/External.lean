import Q484.PositiveSection.ProjectiveInputs
import Q484.PositiveSection.ProjectiveGrid
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical TensorProduct
namespace Q484.ChartFull
open Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false

/-- Fan–Wan p.84, (19.3) and the global submean bound immediately below.
Only the restriction of their algebraic section to D₊(h) occurs. In the
frame h^M its regular coordinate belongs to Γ(D₊(h)) ⊗[K] ℂ. -/
def characterSection84 {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {r : ℕ}
    (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb] (i : Fin r)
    (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)) : Prop :=
  let U := emb ⁻¹ᵁ U K i
  let hU := (affine_U K i).preimage emb
  let coord := fun k => q (X k)
  let g := Module.finrank K (lieSpace A.variety A.origin)
  emb ≫ projection (Fin r) K = A.variety.hom →
  (∀ p, q p = emb.app (ProjectiveChart.U K i) (chartEquiv K i p)) →
  ∀ (hbase : hU.isoSpec.inv ≫ U.ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left,U))))
    (s : U.toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = U.ι)
    {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ),
    complexExponential E exp → Function.Surjective exp →
    (∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) →
    let f := fun m φ => character e exp m (E.chartLiftPoint hU hbase s hs φ)
    (∀ m, regularAnalytic (f m)) → growth19 coord f →
    ∃ c : ℕ, ∀ᶠ b : ℕ in atTop, ∀ (R : ℕ → ℝ) (M : ℕ → ℕ), Tendsto R atTop atTop →
      Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
      ∀ (m : Fin n → ℤ) (L : ℝ), 1 ≤ L → (∀ k, ‖(m k : ℂ)‖ ≤ L) →
      let eta := (R j ^ b)⁻¹
      let H := C * (M j : ℝ)^g * Real.exp (C * L * (eta ^ c)⁻¹)
      ∃ a : Γ(A.variety.left,U) ⊗[K] ℂ,
        (∀ φ, ‖chartEval φ a * frame coord φ ^ M j‖ ≤ H * (1 + eta⁻¹)) ∧
        ∀ φ, 4 * eta ≤ ‖frame coord φ‖ →
          ‖(chartEval φ a * frame coord φ ^ M j) / frame coord φ ^ M j - f m φ‖ ≤
            H * eta⁻¹ * (1/2 : ℝ)^(M j)

theorem restrict_character {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n r : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb] (i : Fin r)
    (he : emb ≫ projection (Fin r) K = A.variety.hom)
    (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (hq : ∀ a, q a = emb.app (U K i) (chartEquiv K i a))
    (s : (emb ⁻¹ᵁ U K i).toScheme ⟶ E.total.left)
    (hs : s ≫ E.projection.left = (emb ⁻¹ᵁ U K i).ι)
    (externalFW : characterSection84 E emb i q) :
    let U := emb ⁻¹ᵁ U K i
    let hU := (affine_U K i).preimage emb
    let coord := fun k => q (X k)
    ∃ (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ)), (∀ v, exp (e (u v)) = E.ambientKernel ℂ v) ∧
    ∃ hbase : hU.isoSpec.inv ≫ U.ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left,U))),
    let f := fun m φ => character e exp m (E.chartLiftPoint hU hbase s hs φ)
    section19 (Module.finrank K (lieSpace A.variety A.origin)) coord f ∧ growth19 coord f := by
  intro U hU coord
  letI := E.ambientT2Space ℂ
  letI := E.ambientLocallyCompactSpace (L := ℂ)
  obtain ⟨C,good⟩ := periodParameters E e
  obtain ⟨u,hu⟩ := hexp.kernelLift onto C good e
  have hbase : hU.isoSpec.inv ≫ U.ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left, U))) :=
    (Category.assoc _ _ _).symm.trans (sectionAlgebra_fromSpec (A := A.variety) U hU)
  have hg := affine_section_growth hexp onto C good e ker emb i he hbase q hq s hs
  obtain ⟨c,hf⟩ := externalFW he hq hbase s hs e exp hexp onto ker
    (fun m _ p ha => local_section_character_analytic hexp onto C good e ker
      (E.chartLift hU hbase s hs) p ha m) hg
  refine ⟨u,hu,hbase,⟨c,?_⟩,hg⟩
  filter_upwards [hf] with b hb
  intro R M hR hM
  obtain ⟨D,hD,hj⟩ := hb R M hR hM
  refine ⟨D,hD,?_⟩
  filter_upwards [hj,hR.eventually (eventually_gt_atTop 0)] with j h hr
  intro m L hL hm eta H
  obtain ⟨a,ha,he'⟩ := h m L hL hm
  refine ⟨a,ha,?_⟩
  intro φ hφ
  have hp : 0 < eta := inv_pos.mpr (pow_pos hr _)
  have hn : frame coord φ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0 < 4*eta) hφ)
  rw [← mul_div_cancel_right₀ (PositiveSection.chartEval φ a) (pow_ne_zero (M j) hn)]
  exact he' φ hφ

end Q484.ChartFull
