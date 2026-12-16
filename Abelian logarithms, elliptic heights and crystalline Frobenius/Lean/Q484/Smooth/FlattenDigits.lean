import Q484.Smooth.MixedDigit
import Q484.Smooth.DigitWord

namespace Q484.Smooth

variable {k : ℕ}

noncomputable def digitLetters (m : ℕ) (d : Fin k → ℤ) :=
  (List.ofFn fun j => mixedLetters (digitFactor m (d j) j)).flatten

theorem digitLetters_length (m : ℕ) (d : Fin k → ℤ) :
    (digitLetters m d).length = k * (3 * 2^k) := by
  have aux (l : List (Fin k)) :
      (l.map (fun j => mixedLetters (digitFactor m (d j) j))).flatten.length =
        l.length * (3 * 2^k) := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.map_cons, List.flatten_cons, List.length_append, mixedLetters_length,
        ih, List.length_cons]
      ring
  simpa only [List.map_ofFn, Function.comp_def, id_eq, List.length_ofFn, digitLetters]
    using aux (List.ofFn (id : Fin k → Fin k))

theorem digitLetters_prod {Y : Type*} [Fintype Y] [DecidableEq Y]
    (m : ℕ) (d : Fin k → ℤ)
    (Z : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix Y Y ℂ) :
    ((digitLetters m d).map Z).prod =
      (List.ofFn fun j => ((mixedLetters (digitFactor m (d j) j)).map Z).prod).prod := by
  have aux (l : List (Fin k)) :
      ((l.map (fun j => mixedLetters (digitFactor m (d j) j))).flatten.map Z).prod =
        (l.map fun j => ((mixedLetters (digitFactor m (d j) j)).map Z).prod).prod := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.map_cons, List.flatten_cons, List.map_append, List.prod_append, ih,
        List.map_cons, List.prod_cons]
  simpa only [List.map_ofFn, Function.comp_def, id_eq, digitLetters]
    using aux (List.ofFn (id : Fin k → Fin k))

end Q484.Smooth

