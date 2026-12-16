import Q484.Readout.TranslatedChart
import Mathlib

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical

namespace Q484.FourierCut
open Q484.Readout Q484.Geometry Q484.Arch Q484.TangentBase

variable {n d : ℕ} {σ : Type} [Fintype σ]

theorem uniformCoordinateBall {Ω : Set (Fin d → ℝ)} {margin : ℝ}
    (hΩ : Bornology.IsBounded Ω) (hmargin : 0 < margin)
    (z : (Fin d → ℂ) → σ → ℂ)
    (ha : ∀ x ∈ Ω, ∀ i, AnalyticAt ℂ (fun y => z y i) (fun j => (x j : ℂ))) :
    ∃ ρ W : ℝ, 0 < ρ ∧ 1 ≤ W ∧ ∀ x, margin < Metric.infDist x Ωᶜ →
      (∀ i, AnalyticOnNhd ℂ (fun y => z y i) (Metric.closedBall (fun j => (x j : ℂ)) ρ)) ∧
      ∀ y ∈ Metric.closedBall (fun j => (x j : ℂ)) ρ, ∀ i, ‖z y i‖ ≤ W := by
  let S := {x | margin ≤ Metric.infDist x Ωᶜ}
  have hs : S ⊆ Ω := by
    intro x hx
    by_contra hn
    exact hmargin.not_ge (le_trans hx (Metric.infDist_zero_of_mem
      (show x ∈ Ωᶜ from hn)).le)
  have hc : IsCompact S := by
    exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le continuous_const (Metric.continuous_infDist_pt Ωᶜ),
      (hΩ.subset hs)⟩
  let c : (Fin d → ℝ) → Fin d → ℂ := fun x j => x j
  have hk : IsCompact (c '' S) := hc.image (by unfold c; fun_prop)
  let U := {y | ∀ i, AnalyticAt ℂ (fun w => z w i) y}
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact eventually_all.mpr (fun i => (hy i).eventually_analyticAt)
  obtain ⟨ρ, hp, hr⟩ := hk.exists_cthickening_subset_open hu
    (by rintro _ ⟨x, hx, rfl⟩; exact ha x (hs hx))
  have hz : ContinuousOn z (Metric.cthickening ρ (c '' S)) :=
    fun y hy => (continuousAt_pi.mpr fun i => (hr hy i).continuousAt).continuousWithinAt
  have ht : IsCompact (Metric.cthickening ρ (c '' S)) := hk.cthickening
  obtain ⟨W, hw⟩ := ht.exists_bound_of_continuousOn hz
  refine ⟨ρ, max 1 W, hp, le_max_left _ _, ?_⟩
  intro x hx
  have hb := Metric.closedBall_subset_cthickening
    (show c x ∈ c '' S from ⟨x, hx.le, rfl⟩) ρ
  exact ⟨fun i _ hy => hr (hb hy) i, fun y hy i =>
    (norm_le_pi_norm (z y) i).trans ((hw y (hb hy)).trans (le_max_right _ _))⟩

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : VectorExtension A}
  {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}

set_option maxHeartbeats 2400000

noncomputable def chartCoordinates
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ) (b : fieldRows E.total ℂ)
    (M : (Fin d → ℂ) →L[ℂ] (Fin n → ℂ)) (y : Fin d → ℂ) : σ → ℂ :=
  if h : (b + exp (t.symm (M y))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U then
    C.eval (b + exp (t.symm (M y))).toMul h else 0

theorem coordinateBall (h : complexExponential E exp)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ) (b : fieldRows E.total ℂ)
    (M : (Fin d → ℂ) →L[ℂ] (Fin n → ℂ))
    {Ω : Set (Fin d → ℝ)} {margin : ℝ} (hΩ : Bornology.IsBounded Ω) (hmargin : 0 < margin)
    (hm : ∀ x ∈ Ω, (b + exp (t.symm (M (fun j => (x j : ℂ))))).toMul.left
      (⊥ : PrimeSpectrum ℂ) ∈ C.U) :
    ∃ ρ W : ℝ, 0 < ρ ∧ 1 ≤ W ∧ ∀ x, margin < Metric.infDist x Ωᶜ →
      (∀ i, AnalyticOnNhd ℂ (fun y => chartCoordinates (E := E) exp t C b M y i)
        (Metric.closedBall (fun j => (x j : ℂ)) ρ)) ∧
      ∀ y ∈ Metric.closedBall (fun j => (x j : ℂ)) ρ, ∀ i,
        ‖chartCoordinates (E := E) exp t C b M y i‖ ≤ W := by
  apply uniformCoordinateBall hΩ hmargin
  intro x hx i
  let a : Fin d → ℂ := fun j => x j
  obtain ⟨f, hf, he⟩ := Q484.Readout.translatedChart h t C (b + exp (t.symm (M a))) (hm x hx) i
  let u := fun y => M y - M a
  have hu : AnalyticAt ℂ u a := (M.analyticAt a).sub analyticAt_const
  have h0 : u a = 0 := sub_self _
  rw [← h0] at hf he
  apply (hf.comp hu).congr
  filter_upwards [hu.continuousAt.eventually he] with y hy
  have hy' : b + exp (t.symm (M a)) + exp (t.symm (u y)) = b + exp (t.symm (M y)) := by
    rw [add_assoc, ← map_add, ← map_add]
    simp [u]
  rw [hy'] at hy
  obtain ⟨hm', he'⟩ := hy
  simp only [Function.comp_apply, chartCoordinates, dite_eq_left hm']
  exact he'

end Q484.FourierCut
