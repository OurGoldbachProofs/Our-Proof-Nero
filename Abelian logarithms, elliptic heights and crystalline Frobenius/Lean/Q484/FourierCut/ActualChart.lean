import Q484.FourierCut.CoordinateBall
import Q484.FourierCut.GridLift
import Q484.FourierCut.Polynomial

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.FourierCut
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout Q484.Main

theorem family_generatorBalls {Idx σ : Type} [Fintype Idx] {d : ℕ}
    {Ω : Set (Fin d → ℝ)} {margin : ℝ} (z : Idx → (Fin d → ℂ) → σ → ℂ)
    (h : ∀ a, ∃ ρ W : ℝ, 0 < ρ ∧ 1 ≤ W ∧ generatorBalls (z a) Ω margin ρ W) :
    ∃ ρ W : ℝ, 0 < ρ ∧ 1 ≤ W ∧
      generatorBalls (fun y (i : Idx × σ) => z i.1 y i.2) Ω margin ρ W := by
  have hfin (s : Finset Idx) : ∃ ρ W : ℝ, 0 < ρ ∧ 1 ≤ W ∧
      ∀ a ∈ s, generatorBalls (z a) Ω margin ρ W := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 1, zero_lt_one, le_rfl, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨r, w, hr, hw, hs⟩ := ih
      obtain ⟨t, v, ht, hv, ha⟩ := h a
      refine ⟨min r t, max w v, lt_min hr ht, hw.trans (le_max_left _ _), ?_⟩
      intro i hi x hx
      rcases Finset.mem_insert.mp hi with rfl | hi
      · obtain ⟨hu, hb⟩ := ha x hx
        exact ⟨fun l y hy => hu l y (Metric.closedBall_subset_closedBall (min_le_right r t) hy),
          fun y hy l => (hb y (Metric.closedBall_subset_closedBall (min_le_right r t) hy) l).trans
            (le_max_right _ _)⟩
      · obtain ⟨hu, hb⟩ := hs i hi x hx
        exact ⟨fun l y hy => hu l y (Metric.closedBall_subset_closedBall (min_le_left r t) hy),
          fun y hy l => (hb y (Metric.closedBall_subset_closedBall (min_le_left r t) hy) l).trans
            (le_max_left _ _)⟩
  obtain ⟨r, w, hr, hw, hs⟩ := hfin Finset.univ
  exact ⟨r, w, hr, hw, fun x hx =>
    ⟨fun i => (hs i.1 (Finset.mem_univ _) x hx).1 i.2,
      fun y hy i => (hs i.1 (Finset.mem_univ _) x hx).2 y hy i.2⟩⟩

set_option maxHeartbeats 2600000

variable {Idx σ K : Type} [Fintype σ] [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {n k N : ℕ} [NeZero N]




variable (exp : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) →+ fieldRows E.total ℂ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))) (t : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) ≃ₗ[ℂ] (Fin n → ℂ)) (u : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    (C : Idx → RegularChart E.total E.origin σ) (b : Idx → fieldRows E.total ℂ)
    (r : Idx → Fin k) (j : Idx → Option (Fin n))

noncomputable def actualChart (y : Fin (Fintype.card (Fin k × Letter (Fin n))) → ℂ) (i : Idx × σ) : ℂ :=
  chartCoordinates (E := E) exp t (C i.1) (b i.1)
    (gridComplexLift e t u (r i.1) (j i.1)) y i.2

theorem actualChart_balls [Fintype Idx]
    (h : complexExponential E exp) {Ω : Set (Fin (Fintype.card (Fin k × Letter (Fin n))) → ℝ)} {margin : ℝ}
    (hΩ : Bornology.IsBounded Ω) (hmargin : 0 < margin)
    (hm : ∀ i, ∀ x ∈ Ω, (b i + exp (t.symm (gridComplexLift e t u (r i) (j i)
      (fun l => (x l : ℂ))))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (C i).U) :
    ∃ ρ W : ℝ, 0 < ρ ∧ 1 ≤ W ∧
      generatorBalls (actualChart (E := E) exp e t u C b r j) Ω margin ρ W := by
  exact family_generatorBalls (fun i => chartCoordinates (E := E) exp t (C i) (b i)
    (gridComplexLift e t u (r i) (j i))) (fun i =>
      coordinateBall h t (C i) (b i) _ hΩ hmargin (hm i))

variable (p : Fin k → FullGrid (Fin n) N)
    (hp : ∀ i, (b i + exp (t.symm (gridLog e t u (p (r i)) (j i)))).toMul.left
      (⊥ : PrimeSpectrum ℂ) ∈ (C i).U)

include hp in
theorem actualChart_gridPoint :
    actualChart (E := E) exp e t u C b r j
      (fun l => (gridPoint (fullGridFlatten (Fin n) N k p) l : ℂ)) =
    fun i : Idx × σ => (C i.1).eval
      (b i.1 + exp (t.symm (gridLog e t u (p (r i.1)) (j i.1)))).toMul (hp i.1) i.2 := by
  funext i
  simp only [actualChart, chartCoordinates, gridComplexLift_gridPoint, dite_eq_left (hp i.1)]

include hp in
theorem actualChart_poly_gridPoint {F : Type*} [Field F]
    (τ : F →+* ℂ) (q : MvPolynomial (Idx × σ) F) :
    conjugatePolynomial τ q (actualChart (E := E) exp e t u C b r j)
      (fun l => (gridPoint (fullGridFlatten (Fin n) N k p) l : ℂ)) =
    MvPolynomial.eval (fun i : Idx × σ => (C i.1).eval
      (b i.1 + exp (t.symm (gridLog e t u (p (r i.1)) (j i.1)))).toMul (hp i.1) i.2)
        (MvPolynomial.map τ q) := by
  unfold conjugatePolynomial
  rw [actualChart_gridPoint (E := E) exp e t u C b r j p hp]

end Q484.FourierCut



