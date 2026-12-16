import Q484.Compression.ChainBudget

namespace Q484.Smooth

variable {I S W : Type*} [Fintype I] [DecidableEq I]

theorem diagonal_word_prod (f : S → I → ℂ) (l : List S) :
    (l.map (fun s => Matrix.diagonal (f s))).prod =
      Matrix.diagonal (fun i => (l.map (fun s => f s i)).prod) := by
  induction l with
  | nil =>
    ext i j : 1
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  | cons s l ih =>
    simp only [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]
    <;> rfl

theorem slice_diagonal (f : S → I → ℂ) (word : W → List S) (w : W) (i j : I) :
    Q484.Compression.slice (fun s => Matrix.diagonal (f s)) word 1 1 (w, i, j) =
      if i = j then ((word w).map (fun s => f s i)).prod else 0 := by
  simp only [Q484.Compression.slice, one_mul, mul_one, diagonal_word_prod,
    Matrix.diagonal_apply]

end Q484.Smooth
