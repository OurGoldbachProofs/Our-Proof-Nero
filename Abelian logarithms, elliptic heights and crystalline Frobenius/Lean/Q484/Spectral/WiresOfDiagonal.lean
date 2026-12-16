import Q484.Spectral.FullWire
import Q484.Spectral.DistinctWire
import Q484.Spectral.CoincidentWire

namespace Q484.Spectral
open Real
open scoped Classical

theorem WholePlane.allWires_of_diagonals {Δ : Set (ℝ × ℝ) → ℝ}
    (G : WholePlane Δ) (diag : G.diagonals)
    (pair : ∀ p q, Δ {p,q} = (cartesianLength p q + cartesianLength q p) / 2) :
    G.allWires := by
  intro S inst p hp ap q D fin hd
  by_cases h : q false = q true
  · exact coincidentWire_law (G.atSites S p hp ap) p _ q h D hd
  have hi : Function.Injective q := by
    intro i j hij
    cases i <;> cases j <;> first | rfl | exact (h hij).elim | exact (h hij.symm).elim
  let _ : Nonempty D := Fintype.card_pos_iff.mp hd
  have v := diag S p hp ap (Set.range q) ⟨_, false, rfl⟩ D
  have symm : cartesianLength (p (q true)) (p (q false)) =
      cartesianLength (p (q false)) (p (q true)) := by
    unfold cartesianLength
    congr 1
    ring
  rw [wire_image, pair, symm, add_self_div_two] at v
  dsimp only
  rw [(G.atSites S p hp ap).distinctWire q hi D]
  exact ⟨fullDiagonal_positive (G.atSites S p hp ap) (Set.range q) D, v⟩

end Q484.Spectral
