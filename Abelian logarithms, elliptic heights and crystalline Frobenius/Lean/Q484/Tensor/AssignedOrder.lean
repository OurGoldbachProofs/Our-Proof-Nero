import Q484.Tensor.AssignedChain
import Q484.Smooth.SliceWord

namespace Q484.Tensor
open Q484.Spectral Q484.Smooth

def reversedBits (s : ℕ) : (Fin s → Fin 2) ≃ (Fin s → Bool) where
  toFun w j := decide (w j.rev = 1)
  invFun w i := if w i.rev then 1 else 0
  left_inv w := by
    funext i
    simp only [Fin.rev_rev]
    generalize w i = b
    fin_cases b <;> decide
  right_inv w := by
    funext i
    simp only [Fin.rev_rev]
    cases w i <;> decide

variable {s : ℕ} {X K : Type*} [Fintype X] [DecidableEq X] [Field K]

theorem gaugeProduct_word (B : Fin s × Bool → Matrix X X K)
    (w : Fin s → Fin 2) (M : ℕ → Matrix X X K)
    (h : ∀ i : Fin s, M i.val = B (i.rev, decide (w i = 1))) :
    gaugeProduct M s = ((word (reversedBits s w)).map B).prod := by
  have order (n : ℕ) : gaugeProduct M n = ((List.range n).reverse.map M).prod := by
    induction n with
    | zero => simp [gaugeProduct]
    | succ n ih => simp [gaugeProduct, List.range_succ, ih]
  rw [order, word, List.map_map]
  apply congrArg List.prod
  apply List.ext_getElem
  · simp
  intro n hn hn'
  have hn0 : n < s := by simpa using hn
  simp only [List.getElem_map, List.getElem_reverse, List.length_range,
    List.getElem_range, List.getElem_finRange, Function.comp_apply]
  have he := h (Fin.rev ⟨n,hn0⟩)
  rw [Fin.rev_rev] at he
  simpa [Fin.rev, reversedBits, Nat.sub_sub, Nat.add_comm] using he

end Q484.Tensor
