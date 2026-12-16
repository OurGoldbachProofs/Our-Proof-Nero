import Q484.Tubes.Cover
import Q484.Tubes.Grid
import Q484.Tubes.Shift

namespace Q484.Tubes
open MeasureTheory

theorem local_grid_count {d : ℕ} {X : Type*} [MeasurableSpace X]
    (f : (Fin d → ℝ) → ℝ) (L D A : ℝ) (hL : 0 ≤ L) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hlip : ∀ x y, f x - f y ≤ L * dist x y)
    (localBox : ∀ y ∈ Set.Icc (0 : Fin d → ℝ) (fun _ => 1),
      ∃ b : Box (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) X f,
      y ∈ interior b.domain) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (N : ℕ) (R η : ℝ), 0 < N → 1 ≤ R →
      η ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ η →
      ∀ (G : Type) (e : G ≃ (Fin d → Fin N)) (s : Finset G),
      (∀ i ∈ s, ∃ y, dist (fun k => (e i k).val / (N : ℝ)) y ≤ D * η ∧ f y ≤ η) →
      s.card ≤ ⌊K * (R ^ A)⁻¹ * (N : ℝ)^d⌋₊ := by
  classical
  obtain ⟨s, hs⟩ := finite_boxes isCompact_Icc localBox
  have sub : Set.pi Set.univ (fun _ : Fin d => Set.Ico (0 : ℝ) 1) ⊆
      Set.Icc (0 : Fin d → ℝ) (fun _ => 1) := by
    intro x hx
    exact ⟨fun k => (hx k (Set.mem_univ k)).1, fun k => (hx k (Set.mem_univ k)).2.le⟩
  obtain ⟨c,K,hc,hK,h⟩ := grid_decay f L D A hL hD hA hlip
    (fun b : ↥s => b.val) (sub.trans hs)
  refine ⟨c,K,hc,hK,?_⟩
  intro N R η hN hR he hm G e bad hb
  exact shift_count hN bad (h N R η hN hR he hm G e bad hb)

end Q484.Tubes

