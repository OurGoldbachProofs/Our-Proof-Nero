import Q484.Tensor.Rank

namespace Q484.Tensor

variable {K ι κ α : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- Lines 720–724. The second index numbers identical copies. -/
def repeatedBlock (κ : Type*) [DecidableEq κ] (A : Matrix ι ι K) :
    Matrix (ι × κ) (ι × κ) K :=
  Matrix.blockDiagonal (fun _ : κ => A)

theorem repeatedBlockProd (A : α → Matrix ι ι K) (w : List α) :
    repeatedBlock κ (w.map A).prod =
      (w.map fun a => repeatedBlock κ (A a)).prod := by
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact Matrix.blockDiagonal_one
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← ih]
    exact Matrix.blockDiagonal_mul (fun _ : κ => A a) (fun _ : κ => (w.map A).prod)

theorem repeatedBlockCombination (A : α → Matrix ι ι K) (terms : List (K × List α)) :
    repeatedBlock κ (terms.map fun t => t.1 • (t.2.map A).prod).sum =
      (terms.map fun t => t.1 • (t.2.map fun a => repeatedBlock κ (A a)).prod).sum := by
  induction terms with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact Matrix.blockDiagonal_zero
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih, ← repeatedBlockProd]
    exact (Matrix.blockDiagonal_add
      (fun _ : κ => t.1 • (t.2.map A).prod)
      (fun _ : κ => (ts.map fun s => s.1 • (s.2.map A).prod).sum)).trans
      (congrArg (fun X => X + repeatedBlock κ
        (ts.map fun s => s.1 • (s.2.map A).prod).sum)
        (Matrix.blockDiagonal_smul t.1 (fun _ : κ => (t.2.map A).prod)))

/-- Each occurrence contributes at most its own rank, independent of coefficients. -/
theorem repeatedCombinationCorrection (A : α → Matrix ι ι K)
    (B : α → Matrix (ι × κ) (ι × κ) K) (terms : List (K × List α)) :
    ((terms.map fun t => t.1 • (t.2.map B).prod).sum -
      repeatedBlock κ (terms.map fun t => t.1 • (t.2.map A).prod).sum).rank ≤
      (terms.map fun t => (t.2.map fun a => (B a - repeatedBlock κ (A a)).rank).sum).sum := by
  rw [repeatedBlockCombination]
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [add_sub_add_comm, ← smul_sub]
    refine (rankSumBound _ _).trans (Nat.add_le_add ?_ ih)
    have bound (X : Matrix (ι × κ) (ι × κ) K) : (t.1 • X).rank ≤ X.rank := by
      simpa only [smul_mul_assoc, one_mul] using
        Matrix.rank_mul_le_right (t.1 • (1 : Matrix (ι × κ) (ι × κ) K)) X
    refine (bound _).trans ?_
    simpa only [List.map_map, Function.comp_def] using
      wordCorrectionRank (t.2.map fun a => (B a, repeatedBlock κ (A a)))

end Q484.Tensor
