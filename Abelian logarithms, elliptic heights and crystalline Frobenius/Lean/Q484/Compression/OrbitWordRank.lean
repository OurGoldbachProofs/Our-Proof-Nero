import Q484.Compression.Model
import Q484.Compression.Projection

namespace Q484.Compression
open Q484.Tensor

variable {X H A I L : Type*} [Fintype X] [DecidableEq X]
    [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I]

set_option maxHeartbeats 700000 in
theorem orbit_word_rank (i : Matrix ((H × A) × I) X ℂ)
    (p : Matrix X ((H × A) × I) ℂ) (hp : p * i = 1)
    (V : L → Matrix X X ℂ) (M : L → A → Matrix H H ℂ) (cost : L → ℕ)
    (h : ∀ l, (i * V l * p - repeatedBlock I (Matrix.blockDiagonal (M l))).rank ≤ cost l)
    (w : List L) :
    (i * (w.map V).prod * p - repeatedBlock I
      (Matrix.blockDiagonal (fun a => (w.map fun l => M l a).prod))).rank ≤
      (if w.isEmpty then Fintype.card ((H × A) × I) - Fintype.card X else 0) +
      (w.map cost).sum := by
  have hs := station_compression i p hp V M [(1, w)] 0
  rw [rank_projection_sub_one i p hp] at hs
  simp only [station, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    one_smul, add_zero, Matrix.rank_zero, zero_add] at hs
  refine hs.trans (Nat.add_le_add le_rfl ?_)
  clear hs
  induction w with
  | nil => exact le_rfl
  | cons l w ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h l) ih

end Q484.Compression
