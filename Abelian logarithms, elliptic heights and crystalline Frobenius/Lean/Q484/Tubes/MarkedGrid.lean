import Q484.Tubes.Displacement
import Q484.Tubes.Uniform
import Q484.Tubes.Shift

namespace Q484.Tubes
open MeasureTheory

/-- A row may approach a pole by changing both its marked label and its
base labels. The bound is uniform in the marked label and all grid orders. -/
theorem marked_grid {d : ℕ} {X : Type*} [MeasurableSpace X]
    (f : (Fin d → ℝ) → ℝ) (b : Fin d → ℝ) (B L A : ℝ)
    (hb : ∀ k, |b k| ≤ B) (hB : 0 ≤ B) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hlip : ∀ x y, f x - f y ≤ L * dist x y)
    (localBox : ∀ y ∈ Set.Icc (fun _ : Fin d => -B) (fun _ => 1+B),
      ∃ chart : Box (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) X f,
      y ∈ interior chart.domain) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (N : ℕ) (R η : ℝ), 0 < N → 1 ≤ R →
      η ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ η →
      ∀ a : ℝ, |a| ≤ 1 →
      ∀ (G : Type) (e : G ≃ (Fin d → Fin N)) (s : Finset G),
      (∀ i ∈ s, ∃ (y : Fin d → ℝ) (t : ℝ), |a-t| ≤ η ∧
        dist (fun k => (e i k).val / (N : ℝ)) y ≤ η ∧ f (y + t • b) ≤ η) →
      s.card ≤ ⌊K * (R ^ A)⁻¹ * (N : ℝ)^d⌋₊ := by
  obtain ⟨c,K,hc,hK,h⟩ := uniform_phase f B L (1+B) A hL (by positivity) hA hlip localBox
  refine ⟨c,K,hc,hK,?_⟩
  intro N R η hN hR he hm a ha G e s hs
  refine shift_count hN s (h N R η hN hR he hm (a • b)
    (marked_phase_bound b a B hb ha) G e s ?_)
  intro i hi
  obtain ⟨y,t,ht,hy,hf⟩ := hs i hi
  exact ⟨y + t • b, marked_displacement b _ y a t η B hb hB ht hy, hf⟩

end Q484.Tubes
