import Q484.Tensor.Block

namespace Q484.Compression
open Q484.Tensor

variable {X Y H A I L S E : Type*}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [Fintype I] [DecidableEq I]

/-- The same embedding and retraction are used even for the empty chain. -/
theorem padded_chain (i : Matrix Y X ℂ) (p : Matrix X Y ℂ) (hp : p * i = 1)
    (B : S → Matrix X X ℂ) (w : List S) (out : Matrix E X ℂ) (input : Matrix X E ℂ) :
    out * p * (w.map fun s => i * B s * p).prod * (i * input) =
      out * (w.map B).prod * input := by
  have aux (v : List S) :
      p * (v.map fun s => i * B s * p).prod * i = (v.map B).prod := by
    induction v with
    | nil => simp [hp]
    | cons s v ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hp, Matrix.one_mul]
      simp only [Matrix.mul_assoc] at ih ⊢
      rw [ih]
  rw [← aux]
  simp only [Matrix.mul_assoc]

noncomputable def station (B : L → Matrix X X ℂ) (terms : List (ℂ × List L)) :=
  (terms.map fun t => t.1 • (t.2.map B).prod).sum

theorem diagonal_station (B : L → A → Matrix H H ℂ) (terms : List (ℂ × List L)) :
    Matrix.blockDiagonal (fun a => station (fun l => B l a) terms) =
      station (fun l => Matrix.blockDiagonal (B l)) terms := by
  have prod (w : List L) :
      Matrix.blockDiagonal (fun a => (w.map fun l => B l a).prod) =
        (w.map fun l => Matrix.blockDiagonal (B l)).prod := by
    induction w with
    | nil => exact Matrix.blockDiagonal_one
    | cons l w ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← ih]
      exact Matrix.blockDiagonal_mul (B l) (fun a => (w.map fun k => B k a).prod)
  unfold station
  induction terms with
  | nil => exact Matrix.blockDiagonal_zero
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih, ← prod]
    exact (Matrix.blockDiagonal_add
      (fun a => t.1 • (t.2.map fun l => B l a).prod)
      (fun a => (ts.map fun u => u.1 • (u.2.map fun l => B l a).prod).sum)).trans
      (congrArg (fun M => M + Matrix.blockDiagonal
        (fun a => (ts.map fun u => u.1 • (u.2.map fun l => B l a).prod).sum))
        (Matrix.blockDiagonal_smul t.1 (fun a => (t.2.map fun l => B l a).prod)))

private theorem coefficient_rank (c : ℂ) (D : Matrix Y Y ℂ) :
    (c • D).rank ≤ D.rank := by
  simpa only [smul_mul_assoc, one_mul] using
    Matrix.rank_mul_le_right (c • (1 : Matrix Y Y ℂ)) D

set_option maxHeartbeats 600000 in
/-- Empty words alone require the projection cost. -/
theorem pad_station_rank (i : Matrix Y X ℂ) (p : Matrix X Y ℂ) (hp : p * i = 1)
    (B : L → Matrix X X ℂ) (terms : List (ℂ × List L)) :
    (i * station B terms * p - station (fun l => i * B l * p) terms).rank ≤
      (terms.map fun t => if t.2.isEmpty then (i * p - 1).rank else 0).sum := by
  have prod (w : List L) :
      p * (w.map fun l => i * B l * p).prod = (w.map B).prod * p := by
    induction w with
    | nil => simp
    | cons l w ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.one_mul,
        Matrix.mul_assoc, ih, Matrix.mul_assoc]
  unfold station
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.add_mul,
      add_sub_add_comm, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    refine (rankSumBound _ _).trans (Nat.add_le_add ?_ ih)
    rcases t with ⟨c,w⟩
    cases w with
    | nil =>
      simp only [List.map_nil, List.prod_nil, Matrix.mul_one, List.isEmpty_nil, ↓reduceIte]
      exact coefficient_rank c (i * p - 1)
    | cons l w =>
      have h := prod w
      simp only [Matrix.mul_assoc] at h
      simp [Matrix.mul_assoc, h]

/-- The complete station, including its original correction, is transported
before any rank is charged.  The main action fixes both outer indices. -/
theorem station_compression
    (i : Matrix ((H × A) × I) X ℂ) (p : Matrix X ((H × A) × I) ℂ) (hp : p * i = 1)
    (B : L → Matrix X X ℂ) (M : L → A → Matrix H H ℂ)
    (terms : List (ℂ × List L)) (C : Matrix X X ℂ) :
    (i * (station B terms + C) * p -
      repeatedBlock I (Matrix.blockDiagonal (fun a => station (fun l => M l a) terms))).rank ≤
      C.rank + ((terms.map fun t => if t.2.isEmpty then (i * p - 1).rank else 0).sum +
        (terms.map fun t => (t.2.map fun l =>
          (i * B l * p - repeatedBlock I (Matrix.blockDiagonal (M l))).rank).sum).sum) := by
  rw [diagonal_station, Matrix.mul_add, Matrix.add_mul, add_comm, add_sub_assoc]
  refine (rankSumBound _ _).trans (Nat.add_le_add
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)) ?_)
  have split (U V W : Matrix ((H × A) × I) ((H × A) × I) ℂ) :
      U - W = (U - V) + (V - W) := (sub_add_sub_cancel U V W).symm
  rw [split _ (station (fun l => i * B l * p) terms)]
  exact (rankSumBound _ _).trans (Nat.add_le_add (pad_station_rank i p hp B terms)
    (repeatedCombinationCorrection (fun l => Matrix.blockDiagonal (M l))
      (fun l => i * B l * p) terms))

end Q484.Compression
