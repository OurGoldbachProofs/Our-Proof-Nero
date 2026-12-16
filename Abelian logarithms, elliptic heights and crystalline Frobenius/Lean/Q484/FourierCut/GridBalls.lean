import Q484.FourierCut.GridPoles
import Q484.FourierCut.GridFrame
import Q484.FourierCut.Subsite
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.FourierCut
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}

variable {Idx : Type} [Fintype Idx]
open Q484.Scales

noncomputable def gridGenerators {n : ℕ} {σ : Type} [Fintype σ]
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (y : Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℂ) :
    Unit ⊕ (Option (Fin n) × σ) → ℂ :=
  Sum.elim (fun _ => y (Fintype.equivFin (Fin 1 × Letter (Fin n)) (0, .inl ())))
    (fun ai => chartCoordinates (E := E) exp t C 0
      (gridComplexLift e t u (0 : Fin 1) ai.1) y ai.2)

theorem grid_balls
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) {n p : ℕ} {σ : Type} [Fintype σ]
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : Fin p → (A.variety.left ⟶ space Idx K)) (i : Fin p → Idx)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ) (j₀ : Fin p)
    (hC : (E.projection.left ≫ f j₀) ⁻¹ᵁ U K (i j₀) ≤ C.U) :
    ∃ (B : ℝ) (r : ℕ), 2 ≤ B ∧
    ∀ (eta : ℝ) (S : Set (Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℝ)),
      0 < eta → eta ≤ 1 →
      (∀ y ∈ S, ∀ l, eta ≤ y l ∧ y l ≤ 1 - eta) →
      (∀ y ∈ S, ∀ a j, eta ≤ projectiveNorm (projectPoint E (f j)
        (exp (t.symm (gridComplexLift e t u (0 : Fin 1) a (complexify y))))) (i j)) →
      generatorBalls (gridGenerators (E := E) exp e t u C) S eta
        (eta / (2 * B)) (B * (eta ^ r)⁻¹) := by
  classical
  have hd : 0 < Fintype.card (Fin 1 × Letter (Fin n)) := Fintype.card_pos
  choose B r hB hb using fun a => projective_chart_balls hexp t 0
    (gridComplexLift e t u (0 : Fin 1) a) hd (E.projection.left ≫ f j₀) (i j₀) C hC
  obtain ⟨T,hT⟩ := (Set.finite_range B).bddAbove
  obtain ⟨s,hs⟩ := (Set.finite_range r).bddAbove
  let L := max 2 T
  have hL : 2 ≤ L := le_max_left _ _
  have hL' : 0 < L := by linarith
  refine ⟨L,s,hL,?_⟩
  intro eta S heta hle hbox hf x hx
  have hmem : x ∈ S := by
    by_contra hn
    exact heta.not_ge (hx.le.trans (Metric.infDist_zero_of_mem (show x ∈ Sᶜ from hn)).le)
  have hg (a : Option (Fin n)) :
      (∀ l, AnalyticOnNhd ℂ (fun y => chartCoordinates (E := E) exp t C 0
        (gridComplexLift e t u (0 : Fin 1) a) y l)
          (Metric.closedBall (complexify x) (eta / (2 * B a)))) ∧
      ∀ y ∈ Metric.closedBall (complexify x) (eta / (2 * B a)), ∀ l,
        ‖chartCoordinates (E := E) exp t C 0 (gridComplexLift e t u (0 : Fin 1) a) y l‖ ≤
          B a * (eta ^ r a)⁻¹ := by
    obtain ⟨_,_,hballs⟩ := hb a eta eta heta heta hle
    apply hballs x
    have hn : (siteDomain eta (fun _ : Fin 1 => {y |
        projectiveNorm ((0 + exp (t.symm (gridComplexLift e t u (0 : Fin 1) a
          (complexify y)))).toMul.left ≫ E.projection.left ≫ f j₀) (i j₀) < eta}))ᶜ.Nonempty := by
      exact ⟨0, fun h0 => heta.not_ge (h0.1 ⟨0,hd⟩).1⟩
    apply hx.trans_le
    apply (Metric.le_infDist hn).mpr
    intro y hy
    apply Metric.infDist_le_dist_of_mem
    intro hys
    apply hy
    refine ⟨hbox y hys, fun _ => ?_⟩
    simp only [Set.mem_setOf_eq, zero_add, not_lt]
    exact hf y hys a j₀
  have hBL (a) : B a ≤ L := (hT (Set.mem_range_self a)).trans (le_max_right _ _)
  have hr (a) : eta / (2 * L) ≤ eta / (2 * B a) := by
    have hp := zero_lt_one.trans_le (hB a)
    exact div_le_div_of_nonneg_left heta.le (by positivity)
      (mul_le_mul_of_nonneg_left (hBL a) (by norm_num))
  constructor
  · intro z y hy
    cases z with
    | inl v =>
      let proj : (Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.proj (Fintype.equivFin (Fin 1 × Letter (Fin n)) (0, .inl ()))
      exact proj.analyticAt y
    | inr ai => exact (hg ai.1).1 ai.2 y (Metric.closedBall_subset_closedBall (hr ai.1) hy)
  · intro y hy z
    cases z with
    | inl v =>
      let l := Fintype.equivFin (Fin 1 × Letter (Fin n)) (0, .inl ())
      have hdist : dist (y l) (x l : ℂ) ≤ eta / (2 * L) :=
        (dist_pi_le_iff (by positivity : 0 ≤ eta / (2 * L))).mp (Metric.mem_closedBall.mp hy) l
      have hrad : eta / (2 * L) ≤ eta := div_le_self heta.le (by linarith)
      have hw : 1 ≤ (eta ^ s)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity), one_mul]
        exact pow_le_one₀ heta.le hle
      change ‖y l‖ ≤ _
      have hdiff := norm_sub_norm_le (y l) (x l : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (heta.le.trans (hbox x hmem l).1)] at hdiff
      rw [dist_eq_norm] at hdist
      refine le_trans ?_ (le_mul_of_one_le_right hL'.le hw)
      linarith only [hdiff, hdist, hrad, (hbox x hmem l).2, hL]
    | inr ai =>
      refine ((hg ai.1).2 y (Metric.closedBall_subset_closedBall (hr ai.1) hy) ai.2).trans ?_
      exact mul_le_mul (hBL ai.1) (by
        rw [← one_div, ← one_div (eta ^ s)]
        exact one_div_le_one_div_of_le (pow_pos heta s)
          (pow_le_pow_of_le_one heta.le hle (hs (Set.mem_range_self ai.1)))) (by positivity) hL'.le

end Q484.FourierCut
