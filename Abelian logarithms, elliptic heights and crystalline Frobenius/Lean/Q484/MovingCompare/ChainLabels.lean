import Q484.Smooth.SliceWord

namespace Q484.MovingCompare

variable {s : ℕ}

def reverseBits (w : Fin s → Fin 2) : Fin s → Bool :=
  fun i => decide (w i.rev = 1)

def reverseBitsEquiv (s : ℕ) : (Fin s → Fin 2) ≃ (Fin s → Bool) where
  toFun := reverseBits
  invFun := fun w i => if w i.rev then 1 else 0
  left_inv := by
    intro w
    funext i
    simp only [reverseBits, Fin.rev_rev]
    generalize w i = a
    fin_cases a <;> decide
  right_inv := by
    intro w
    funext i
    simp only [reverseBits, Fin.rev_rev]
    cases w i <;> decide

def reverseLabel (hs : 0 < s) (w : Fin s → Fin 2) (j : ℕ) : Fin s × Bool :=
  let i : Fin s := if h : j < s then ⟨j,h⟩ else ⟨0,hs⟩
  (i.rev, decide (w i = 1))

theorem reverseLabel_bit (hs : 0 < s) (j : Fin s) (w w' : Fin s → Fin 2)
    (h : w j = w' j) : reverseLabel hs w j.val = reverseLabel hs w' j.val := by
  simp [reverseLabel, j.isLt, h]

theorem reverseLabel_word (hs : 0 < s) (w : Fin s → Fin 2) :
    Q484.Smooth.word (reverseBits w) = (List.range s).reverse.map (reverseLabel hs w) := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  have lt : i < s := by simpa using hi
  have lt' : s - 1 - i < s := by omega
  simp only [Q484.Smooth.word, List.getElem_map, List.getElem_finRange, List.getElem_reverse,
    List.length_range, List.getElem_range]
  unfold reverseBits reverseLabel
  simp only [dif_pos lt']
  change ((⟨i,lt⟩ : Fin s), decide (w (⟨i,lt⟩ : Fin s).rev = 1)) =
    ((⟨s - 1 - i,lt'⟩ : Fin s).rev, decide (w ⟨s - 1 - i,lt'⟩ = 1))
  have he : (⟨i,lt⟩ : Fin s).rev = ⟨s - 1 - i,lt'⟩ := by
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  rw [← he, Fin.rev_rev]

end Q484.MovingCompare
