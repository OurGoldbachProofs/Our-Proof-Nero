import Q484.FourierCut.ProjectiveRows
import Q484.FourierCut.ProjectiveBalls

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.FourierCut
open Q484.Tubes Q484.Projection.ProjectiveChart Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout

noncomputable def periodChartMap {V G : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup G]
    {d n : ℕ} {exp : V →+ G} (t : V ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin d) ℤ exp.ker) (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V) :
    (Fin d → ℂ) →L[ℂ] (Fin n → ℂ) :=
  let L : (Fin d → ℂ) →ₗ[ℂ] V :=
    { toFun := fun z ↦ ∑ j, z j • comparison (1 ⊗ₜ[ℤ] basis j)
      map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum,
        smul_smul, smul_eq_mul] }
  (t.toLinearMap.comp L).toContinuousLinearMap

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : VectorExtension A} {σ : Type} [Fintype σ]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem projective_sites
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n g : ℕ} {m : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (inc : ∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    (e : A.variety.left ⟶ space (Fin m) K) (i : Fin m) (hi : e ⁻¹ᵁ U K i ≠ ⊥)
    (C : RegularChart E.total E.origin σ) (hC : (E.projection.left ≫ e) ⁻¹ᵁ U K i ≤ C.U) :
    ∃ (c T B : ℝ) (k : ℕ), 0 < c ∧ 0 ≤ T ∧ 1 ≤ B ∧
    ∀ (N W D R : ℕ) (margin δ : ℝ), 0 < N → 1 ≤ (W : ℝ) → T ≤ W →
      8 * margin ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * margin → 0 < margin → margin ≤ 1 → 0 < δ →
      (δ + 3 * margin) * N ≤ D → D * W ^ 40 ≤ N → (2 * (g+1) + 1) * R ^ 40 ≤ W ^ 40 →
      let pole := fun _ : Fin 1 => {x | projectiveNorm (projectPoint E e (label exp basis comparison x)) i < margin}
      0 < margin / (2 * B) ∧ 1 ≤ B * (margin ^ k)⁻¹ ∧
      generatorBalls (chartCoordinates (E := E) exp t C 0 (periodChartMap (exp := exp) t basis comparison))
        (siteDomain δ pole) margin (margin / (2 * B)) (B * (margin ^ k)⁻¹) ∧
      (siteBad N D margin pole).card * R ^ 40 ≤ Fintype.card (Fin (g+1) → Fin N) ∧
      (∀ x ∉ siteBad N D margin pole, 3 * margin ≤ Metric.infDist (gridPoint x) (siteDomain δ pole)ᶜ) ∧
      (∀ y ∈ siteDomain δ pole, ∀ j, δ ≤ y j ∧ y j ≤ 1 - δ) := by
  let M := periodChartMap (exp := exp) t basis comparison
  have he (x : Fin (g+1) → ℝ) :
      (0 : fieldRows E.total ℂ) + exp (t.symm (M (fun j => (x j : ℂ)))) =
        label exp basis comparison x := by
    rw [zero_add]
    change exp (t.symm (t (∑ j, (x j : ℂ) • comparison (1 ⊗ₜ[ℤ] basis j)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  obtain ⟨c,T,hc,hT,ht⟩ := projective_siteTube_count hexp hs t basis comparison inc e i hi
  obtain ⟨B,k,hB,hb⟩ := projective_chart_balls hexp t 0 M (Nat.succ_pos g)
    (E.projection.left ≫ e) i C hC
  refine ⟨c,T,B,k,hc,hT,hB,?_⟩
  intro N W D R margin δ hn hw htW hsmall hmesh hmargin hle hδ hwidth hcap hscale pole
  obtain ⟨hr,hk,hg⟩ := hb δ margin hδ hmargin hle
  refine ⟨hr,hk,?_,site_geometry pole (Nat.succ_pos g) hn hδ hwidth hcap hscale
    (fun _ => ht N W margin hn hw htW hsmall hmesh)⟩
  simp only [he] at hg
  exact hg

end Q484.FourierCut

