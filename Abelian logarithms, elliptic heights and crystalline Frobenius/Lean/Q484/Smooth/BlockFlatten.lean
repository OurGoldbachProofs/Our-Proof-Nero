import Q484.Smooth.BlockTranslate

namespace Q484.Smooth

variable {R Y L : Type*}

def blockFlatten (v : L → R → ℤ) (w : List L) : List ((R → ℤ) ⊕ L) :=
  w.flatMap fun l => [.inl (v l), .inr l, .inl (-v l)]

theorem blockFlatten_length (v : L → R → ℤ) (w : List L) :
    (blockFlatten v w).length = 3 * w.length := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    simp only [blockFlatten, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

variable [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]

noncomputable def blockShiftLetter (N : ℕ) [NeZero N] (Y : Type*) [DecidableEq Y]
    (u : R → ℤ) : Matrix (Y × (R → Fin N)) (Y × (R → Fin N)) ℂ :=
  (1 : Matrix (Y × (R → Fin N)) (Y × (R → Fin N)) ℂ).submatrix
    (Prod.map id (shiftLetters N u)) id

variable (N : ℕ) [NeZero N]

theorem blockShiftLetter_neg (Y : Type*) [DecidableEq Y] (u : R → ℤ) :
    blockShiftLetter N Y (-u) =
    (1 : Matrix (Y × (R → Fin N)) (Y × (R → Fin N)) ℂ).submatrix
      id (Prod.map id (shiftLetters N u)) := by
  unfold blockShiftLetter
  rw [← shiftLetters_symm]
  ext ⟨y,i⟩ ⟨z,j⟩
  simp [Matrix.submatrix, Matrix.one_apply, Equiv.symm_apply_eq]

noncomputable def blockAlphabet (B : L → (R → Fin N) → Matrix Y Y ℂ) :
    ((R → ℤ) ⊕ L) → Matrix (Y × (R → Fin N)) (Y × (R → Fin N)) ℂ :=
  Sum.elim (blockShiftLetter N Y) (fun l => Matrix.blockDiagonal (B l))

theorem blockFlatten_prod (v : L → R → ℤ) (B : L → (R → Fin N) → Matrix Y Y ℂ)
    (w : List L) :
    ((blockFlatten v w).map (blockAlphabet N B)).prod =
      (w.map fun l => shiftBlock N (v l) (B l)).prod := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    change (([Sum.inl (v l), Sum.inr l, Sum.inl (-v l)] ++ blockFlatten v w).map
      (blockAlphabet N B)).prod = _
    rw [List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
      blockAlphabet, Sum.elim_inl, Sum.elim_inr, blockShiftLetter_neg]
    simp only [shiftBlock, blockShiftLetter, Matrix.mul_assoc]

end Q484.Smooth
