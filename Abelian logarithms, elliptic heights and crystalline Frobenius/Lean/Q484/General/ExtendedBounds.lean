import Q484.General.MatrixChainFamily
import Q484.General.LetterBounds
namespace Q484.General
open Q484.Spectral Matrix
variable {X Core Rep : Type} [Fintype X] [DecidableEq X]
  [Fintype Core] [DecidableEq Core] [Fintype Rep] [DecidableEq Rep] {copies n : ℕ}
set_option maxHeartbeats 800000
theorem extended_change_bounds
    (U : Matrix X (Fin copies × (Rep × Core)) ℂ)
    (V : Matrix (Fin copies × (Rep × Core)) X ℂ)
    (ops B E : Fin n × Bool → Matrix X X ℂ)
    (blocks : Fin n × Bool → Fin copies → Matrix Core Core ℂ)
    (D : Fin n × Bool → Matrix (Fin copies × (Rep × Core)) (Fin copies × (Rep × Core)) ℂ)
    (ε : Fin n × Bool → ℝ) (r : Fin n × Bool → ℕ)
    (h : ∀ t, ops t = B t + E t ∧ (∀ x y, ‖E t x y‖ ≤ ε t) ∧
        V * B t * U = assignedBlocks (repeatedInput Rep (blocks t)) + D t ∧ (D t).rank ≤ r t)
    {u v R c budget : ℝ} {width : ℕ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hU : ∀ x y, ‖U x y‖ ≤ u) (hV : ∀ x y, ‖V x y‖ ≤ v)
    (hops : ∀ t x y, ‖ops t x y‖ + ε t ≤ R)
    (hblocks : ∀ t i x y, ‖blocks t i x y‖ ≤ c)
    (hr : ∀ t, r t ≤ width)
    (hbudget : (Fintype.card X : ℝ)^2 * v * R * u + c ≤ budget) :
    ∀ i b, ((extendLetter D i b)ᵀ).rank ≤ width ∧
      ∀ x y, ‖(extendLetter D i b)ᵀ x y‖ ≤ budget := by
  have hB (t x y) : ‖B t x y‖ ≤ R := by
    have he : B t = ops t - E t := by rw [(h t).1, add_sub_cancel_right]
    rw [he, Matrix.sub_apply]
    exact (norm_sub_le _ _).trans ((add_le_add le_rfl ((h t).2.1 x y)).trans (hops t x y))
  intro i b
  rw [Matrix.rank_transpose]
  by_cases hi : i < n
  · let t : Fin n × Bool := (⟨i,hi⟩, decide (b = 1))
    simp only [extendLetter, dif_pos hi, Matrix.transpose_apply]
    refine ⟨(h t).2.2.2.trans (hr t), fun x y => ?_⟩
    exact (letter_change_bound U V (B t) (blocks t) (D t) (h t).2.2.1
      hu hR hc hU hV (hB t) (hblocks t) y x).trans hbudget
  · have hz : 0 ≤ budget := le_trans (by positivity) hbudget
    simp [extendLetter,hi,hz]
end Q484.General
