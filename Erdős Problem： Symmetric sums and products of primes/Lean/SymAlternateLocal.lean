import SymAlternate
import SymCapture

open MeasureTheory Filter
namespace SymPrime
noncomputable section
open scoped Classical

theorem alternate_local {R : Set ℕ} {L : ℕ → ℕ}
    (hl : Tendsto L atTop atTop) (t : ℕ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {ω : Ω} (h : bothSigns R ω) :
    localEvent {k | ∃ r : Fin t → ℕ, StrictMono r ∧ ∀ n,
      radius R L k (((-1:ℝ)^n.val)*σ) (r n)} ω := by
  have hneg : -σ = 1 ∨ -σ = -1 := by
    rcases hσ with hs|hs <;> simp [hs]
  obtain ⟨r,hr,sign⟩ := alternating_radii (fun B => (h B).1) (fun B => (h B).2) hneg
  have steps (i : Fin t) :
      localEvent {k | radius R L k (((-1:ℝ)^i.val)*σ) (r i.val)} ω := by
    apply capture hl (sign i.val).1 (sign i.val).2.1
    simpa only [mul_neg] using (sign i.val).2.2
  have allSteps := localEvent.all
    (s := fun i : Fin t => {k | radius R L k (((-1:ℝ)^i.val)*σ) (r i.val)}) steps
  refine allSteps.mono ?_
  intro k hk
  exact ⟨fun i => r i.val, fun _ _ lt => hr lt, hk⟩

#print axioms alternate_local
end
end SymPrime
