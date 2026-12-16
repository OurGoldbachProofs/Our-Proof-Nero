import Q484.Spectral.LatticeBoundaryBits
import Q484.Spectral.Incidence

namespace Q484.Spectral
open Finset Real
open scoped Classical
attribute [local instance] FixedPorts.positive

theorem incidenceBasisBits {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
    (snap : I → S) (D : I → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] :
    (∑ s, log (Fintype.card (incidenceBasis snap D s)) / log 2) =
      ∑ i, log (Fintype.card (D i)) / log 2 := by
  have hi (i : I) (_ : i ∈ univ) : (Fintype.card (D i) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hs (s : S) (_ : s ∈ univ) : (Fintype.card (incidenceBasis snap D s) : ℝ) ≠ 0 := by
    let : Nonempty (incidenceBasis snap D s) := ⟨fun i => Classical.choice (inferInstance : Nonempty (D i.val))⟩
    exact_mod_cast Fintype.card_ne_zero
  have hcard := Fintype.card_congr (incidenceEquiv snap D)
  rw [Fintype.card_pi, Fintype.card_pi] at hcard
  rw [← sum_div, ← sum_div, ← Real.log_prod hs, ← Real.log_prod hi,
    ← Nat.cast_prod, ← Nat.cast_prod, hcard]

set_option maxHeartbeats 1400000 in
theorem latticeMeshBits {r R : ℕ} {J S : Type} [Fintype J] [Fintype S]
    (P : J → FixedPorts r R) (snap : ↥(latticeLocations P) → S) :
    (∑ s, log (Fintype.card (incidenceBasis snap (latticeBoundaryAlphabet P) s)) / log 2) ≤
      (∑ a, ((P a).sites.card : ℝ) * r * (P a).m) * (R:ℝ)^(r+2) := by
  let : ∀ y, Nonempty (latticeBoundaryAlphabet P y) := fun _ => ⟨fun _ _ _ _ => 0⟩
  refine le_trans (le_of_eq (incidenceBasisBits snap (latticeBoundaryAlphabet P))) ?_
  exact latticeBoundaryBits P

end Q484.Spectral



