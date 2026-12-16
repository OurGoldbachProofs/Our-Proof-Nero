import Mathlib

namespace Q484.Smooth

variable {k : ℕ}

def word (w : Fin k → Bool) : List (Fin k × Bool) :=
  (List.finRange k).map (fun i => (i, w i))

@[simp] theorem word_length (w : Fin k → Bool) : (word w).length = k := by
  simp [word]

theorem word_prod (w : Fin k → Bool) (f : Fin k × Bool → ℂ) :
    ((word w).map f).prod = ∏ i, f (i, w i) := by
  have aux (n : ℕ) (g : Fin n → ℂ) :
      ((List.finRange n).map g).prod = ∏ i, g i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
        ih, Fin.prod_univ_succ]
      rfl
  unfold word
  rw [List.map_map]
  exact aux k (fun i => f (i, w i))

end Q484.Smooth
