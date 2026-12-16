import Q484.Smooth.BlockCharacter
import Q484.Smooth.BlockCross
import Q484.Smooth.ShiftLetters

namespace Q484.Smooth

variable {R Y L V : Type*} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]
  [AddCommGroup V] {N : ℕ} [NeZero N]

noncomputable def shiftBlock (N : ℕ) [NeZero N] (v : R → ℤ)
    (B : (R → Fin N) → Matrix Y Y ℂ) : Matrix (Y × (R → Fin N)) (Y × (R → Fin N)) ℂ :=
  (1 : Matrix (Y × (R → Fin N)) (Y × (R → Fin N)) ℂ).submatrix
    (Prod.map id (shiftLetters N v)) id *
    Matrix.blockDiagonal B *
    (1 : Matrix (Y × (R → Fin N)) (Y × (R → Fin N)) ℂ).submatrix
      id (Prod.map id (shiftLetters N v))

set_option maxHeartbeats 800000 in
theorem blockTranslate [DecidableEq L] (w : List L) (v : L → R → ℤ) (g : L → (R → ℤ) → V)
    (T : V → Matrix Y Y ℂ) (ht : T 0 = 1) (ha : ∀ a b, T (a+b) = T a * T b)
    (z : V) (hg : ∀ x : R → ℤ, (w.map (fun l => g l (x + v l))).sum = z) :
    ((w.map (fun l => shiftBlock N (v l)
      (fun i => T (g l (fun r => (i r).val))))).prod -
      Matrix.blockDiagonal (fun _ : R → Fin N => T z)).rank * N ≤
      Fintype.card (Y × (R → Fin N)) *
        ∑ l ∈ w.toFinset, ∑ r, (v l r).natAbs := by
  classical
  simp only [shiftBlock, blockCharacter_conjugate]
  rw [blockCharacter_prod (fun l i => T (g l (fun r => (shiftLetters N (v l) i r).val))) w]
  refine blockCross w.toFinset v _ _ ?_
  intro i hi
  have eq : (w.map (fun l => T (g l (fun r => (shiftLetters N (v l) i r).val)))).prod =
      (w.map (fun l => T (g l ((fun r => ((i r).val : ℤ)) + v l)))).prod := by
    apply congrArg List.prod
    refine List.map_congr_left (fun l hl => ?_)
    exact congrArg (fun x => T (g l x)) (funext fun r =>
      shiftLetters_inside (v l) i (hi l (List.mem_toFinset.mpr hl)) r)
  have aux (a : List V) : (a.map T).prod = T a.sum := by
    induction a with
    | nil => simp [ht]
    | cons b a ih => simp [ih, ha]
  rw [eq, ← hg (fun r => (i r).val)]
  simpa only [List.map_map, Function.comp_def] using
    aux (w.map (fun l => g l ((fun r => ((i r).val : ℤ)) + v l)))

end Q484.Smooth

