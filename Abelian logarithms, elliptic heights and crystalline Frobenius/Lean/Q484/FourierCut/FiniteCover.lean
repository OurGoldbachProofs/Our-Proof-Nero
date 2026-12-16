import Q484.FourierCut.Sublevel

namespace Q484.FourierCut
open Metric
variable {d p : ℕ} {σ : Type*} [Fintype σ]

def localPole (K : Fin p → Set (Fin d → ℂ)) (h : Fin p → (Fin d → ℂ) → ℂ)
    (η : ℝ) (i : Fin p) : Set (Fin d → ℝ) :=
  {x | (fun j => (x j : ℂ)) ∈ K i ∧ ‖h i (fun j => (x j : ℂ))‖ < η}

theorem finite_generators
    (K : Fin p → Set (Fin d → ℂ)) (hk : ∀ i, IsCompact (K i))
    (hcover : complexCube d ⊆ ⋃ i, K i)
    (δ : Fin p → ℝ) (hδ : ∀ i, 0 < δ i)
    (a : Fin p → ℕ) (f : (Fin d → ℂ) → σ → ℂ)
    (g : Fin p → (Fin d → ℂ) → σ → ℂ) (h : Fin p → (Fin d → ℂ) → ℂ)
    (hh : ∀ i, AnalyticOnNhd ℂ (h i) (cthickening (δ i) (K i)))
    (hg : ∀ i j, AnalyticOnNhd ℂ (fun y => g i y j) (cthickening (δ i) (K i)))
    (he : ∀ i, ∀ y ∈ cthickening (δ i) (K i), h i y ≠ 0 →
      ∀ j, f y j = g i y j / h i y ^ a i) :
    ∃ (C : ℝ) (A : ℕ), 1 ≤ C ∧ ∀ (ε η : ℝ), 0 < ε → 0 < η → η ≤ 1 →
      0 < η / (2 * C) ∧ 1 ≤ C * (η ^ A)⁻¹ ∧
      generatorBalls f (siteDomain ε (localPole K h η)) η (η / (2 * C)) (C * (η ^ A)⁻¹) := by
  choose B hb hu using fun i => poleBall (hk i) (hδ i) (a i) f (g i) (h i) (hh i) (hg i) (he i)
  obtain ⟨C, hc⟩ := (Set.finite_range B).bddAbove
  obtain ⟨A, ha⟩ := (Set.finite_range a).bddAbove
  have hc' : 1 ≤ max 1 C := le_max_left _ _
  refine ⟨max 1 C, A, hc', ?_⟩
  intro ε η hε hp hη
  have hpos := zero_lt_one.trans_le hc'
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_one₀ hp.le hη).trans hc'
  intro x hx
  have hm : x ∈ siteDomain ε (localPole K h η) := by
    by_contra ho
    exact hp.not_ge (hx.le.trans (infDist_zero_of_mem
      (show x ∈ (siteDomain ε (localPole K h η))ᶜ from ho)).le)
  have hcube : (fun j => (x j : ℂ)) ∈ complexCube d :=
    ⟨x, ⟨fun l => hε.le.trans (hm.1 l).1,
      fun l => (hm.1 l).2.trans (sub_le_self _ hε.le)⟩, rfl⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hcube)
  have hb' : 0 < B i := zero_lt_one.trans_le (hb i)
  have hbc : B i ≤ max 1 C := (hc (Set.mem_range_self i)).trans (le_max_right _ _)
  obtain ⟨han, hn⟩ := hu i η hp hη _ hi (le_of_not_gt fun ht => hm.2 i ⟨hi, ht⟩)
  have hr : η / (2 * max 1 C) ≤ η / (2 * B i) :=
    div_le_div_of_nonneg_left hp.le (by positivity) (by gcongr)
  refine ⟨fun j y hy => han j y (closedBall_subset_closedBall hr hy), ?_⟩
  intro y hy j
  refine (hn y (closedBall_subset_closedBall hr hy) j).trans ?_
  apply mul_le_mul hbc _ (by positivity) hpos.le
  rw [← one_div, ← one_div (η ^ A)]
  exact one_div_le_one_div_of_le (by positivity : 0 < η ^ A)
    (pow_le_pow_of_le_one hp.le hη (ha (Set.mem_range_self i)))

end Q484.FourierCut

