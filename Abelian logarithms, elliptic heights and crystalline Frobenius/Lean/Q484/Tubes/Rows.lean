import Q484.Tubes.MarkedGrid

namespace Q484.Tubes
open MeasureTheory

noncomputable def polarRows {G : Type*} [Fintype G] {d N : ℕ}
    (e : G ≃ (Fin d → Fin N)) (f : (Fin d → ℝ) → ℝ)
    (b : Fin d → ℝ) (a η : ℝ) : Finset G := by
  classical
  exact Finset.univ.filter fun i => ∃ (y : Fin d → ℝ) (t : ℝ), |a-t| ≤ η ∧
    dist (fun k => (e i k).val / (N : ℝ)) y ≤ η ∧ f (y + t • b) ≤ η

lemma retained {G : Type*} [Fintype G] {d N : ℕ}
    (e : G ≃ (Fin d → Fin N)) (f : (Fin d → ℝ) → ℝ)
    (b : Fin d → ℝ) (a η : ℝ) {i : G} (hi : i ∉ polarRows e f b a η)
    (y : Fin d → ℝ) (t : ℝ) (ht : |a-t| ≤ η)
    (hy : dist (fun k => (e i k).val / (N : ℝ)) y ≤ η) :
    η < f (y + t • b) := by
  classical
  exact lt_of_not_ge fun h => hi (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, y, t, ht, hy, h⟩)

theorem polarRows_card {d : ℕ} {X : Type*} [MeasurableSpace X]
    (f : (Fin d → ℝ) → ℝ) (b : Fin d → ℝ) (B L A : ℝ)
    (hb : ∀ k, |b k| ≤ B) (hB : 0 ≤ B) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hlip : ∀ x y, f x - f y ≤ L * dist x y)
    (localBox : ∀ y ∈ Set.Icc (fun _ : Fin d => -B) (fun _ => 1+B),
      ∃ chart : Box (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) X f,
      y ∈ interior chart.domain) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (N : ℕ) (R η : ℝ), 0 < N → 1 ≤ R →
      η ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ η →
      ∀ a : ℝ, |a| ≤ 1 →
      ∀ (G : Type) [Fintype G] (e : G ≃ (Fin d → Fin N)),
      (polarRows e f b a η).card ≤ ⌊K * (R ^ A)⁻¹ * (N : ℝ)^d⌋₊ := by
  classical
  obtain ⟨c,K,hc,hK,h⟩ := marked_grid f b B L A hb hB hL hA hlip localBox
  refine ⟨c,K,hc,hK,?_⟩
  intro N R η hN hR he hm a ha G _ e
  exact h N R η hN hR he hm a ha G e _ fun _ hi => (Finset.mem_filter.mp hi).2

end Q484.Tubes
