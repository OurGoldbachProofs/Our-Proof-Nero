import Q484.Corners.Weights

namespace Q484.Smooth
open Q484.Corners
noncomputable section
variable {κ R Ξ W : Type} [Fintype R] [DecidableEq R]
    {k d N : ℕ} (slot : Fin k ↪ R) (j : Fin k → κ → Fin d)

def slotPattern (a : Fin k → κ) : R → Option (Fin d) :=
  Function.extend slot (fun t => some (j t (a t))) (fun _ => none)

theorem slotPattern_prod (z : R → Fin d → ℂ) (a : Fin k → κ) :
    (∏ r, ((slotPattern slot j a r).map (z r)).getD 1) =
      ∏ t, z (slot t) (j t (a t)) := by
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map slot)) (by
    intro r _ hr
    have hn : ¬ ∃ t, slot t = r := by simpa using hr
    rw [slotPattern, Function.extend_apply' _ _ _ hn]
    rfl), Finset.prod_map]
  exact Finset.prod_congr rfl fun t _ => by
    rw [slotPattern, slot.injective.extend_apply]
    rfl

theorem slotPattern_phase [Fintype κ] [DecidableEq κ] {E : Type} [AddCommMonoid E] [Module ℂ E]
    (Δ : Ξ → Finset (Fin k) → (Fin k → Fin N) → W → Fin k → κ → ℤ)
    (ξ : Ξ) (s : Finset (Fin k)) (i : Fin k → Fin N) (w : W)
    (q₀ : (Fin k → κ) → E) (scale : ℂ) (z : R → Fin d → ℂ)
    (hz : ∀ t b, z (slot t) (j t b) = (Δ ξ s i w t b : ℂ)) :
    scale • (∑ a, (∏ r, ((slotPattern slot j a r).map (z r)).getD 1) • q₀ a) =
      ∑ a, (maskedWeight Δ ξ s i w a : ℂ) • (scale • q₀ a) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [slotPattern_prod, maskedWeight, Int.cast_prod, smul_comm]
  simp only [hz]

end
end Q484.Smooth
