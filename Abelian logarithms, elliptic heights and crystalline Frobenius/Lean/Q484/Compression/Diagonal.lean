import Q484.Compression.Model

namespace Q484.Compression
open Q484.Tensor

variable {X Y L : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem station_rank (B M : L → Matrix Y Y ℂ) (r : L → ℕ)
    (bound : ∀ l, (B l - M l).rank ≤ r l) (terms : List (ℂ × List L)) :
    (station B terms - station M terms).rank ≤
      (terms.map fun t => (t.2.map r).sum).sum := by
  unfold station
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [add_sub_add_comm, ← smul_sub]
    refine (rankSumBound _ _).trans (Nat.add_le_add ?_ ih)
    have coeff (D : Matrix Y Y ℂ) : (t.1 • D).rank ≤ D.rank := by
      simpa only [smul_mul_assoc, one_mul] using
        Matrix.rank_mul_le_right (t.1 • (1 : Matrix Y Y ℂ)) D
    refine (coeff _).trans ?_
    have h := wordCorrectionRank (t.2.map fun l => (B l, M l))
    simp only [List.map_map, Function.comp_def] at h
    refine h.trans ?_
    suffices ∀ w : List L, (w.map fun l => (B l - M l).rank).sum ≤ (w.map r).sum from this t.2
    intro w
    induction w with
    | nil => exact le_rfl
    | cons l w hw => exact Nat.add_le_add (bound l) hw

theorem diagonal_station_rank (i : Matrix Y X ℂ) (p : Matrix X Y ℂ) (hp : p * i = 1)
    (B : L → Matrix X X ℂ) (M : L → Matrix Y Y ℂ) (r : L → ℕ)
    (bound : ∀ l, (i * B l * p - M l).rank ≤ r l) (terms : List (ℂ × List L)) :
    (i * station B terms * p - station M terms).rank ≤
      (terms.map fun t => if t.2.isEmpty then (i * p - 1).rank else 0).sum +
      (terms.map fun t => (t.2.map r).sum).sum := by
  rw [← sub_add_sub_cancel (i * station B terms * p)
    (station (fun l => i * B l * p) terms) (station M terms)]
  exact (rankSumBound _ _).trans (Nat.add_le_add (pad_station_rank i p hp B terms)
    (station_rank (fun l => i * B l * p) M r bound terms))

end Q484.Compression
