import Mathlib
namespace Q473Plus.Exact
variable {A : Type*} {n : ℕ}

theorem flatten_blocks (c : Composition n) (v : Fin n → A) :
    (List.ofFn (fun i => List.ofFn (v ∘ c.embedding i))).flatten = List.ofFn v := by
  let l := List.ofFn (fun i => List.ofFn (v ∘ c.embedding i))
  have h (i : ℕ) (hi : i ≤ c.length) :
      (l.take i).flatten = (List.ofFn v).take (c.sizeUpTo i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      let j : Fin c.length := ⟨i,hi⟩
      have hl : i < l.length := by simpa [l] using hi
      rw [List.take_succ_eq_append_getElem hl,List.flatten_append,ih (by omega)]
      have e : l[i] = List.ofFn (v ∘ c.embedding j) := List.getElem_ofFn _
      rw [e,List.flatten_singleton,c.sizeUpTo_succ' j]
      have hn : c.sizeUpTo i + c.blocksFun j ≤ n := by
        rw [← c.sizeUpTo_succ' j]
        exact c.sizeUpTo_le _
      change _ = (List.ofFn v).take (c.sizeUpTo i + c.blocksFun j)
      apply List.ext_getElem
      · simp only [List.length_append,List.length_take,List.length_ofFn]
        omega
      · intro k hk ht
        by_cases b : k < c.sizeUpTo i
        · rw [List.getElem_append_left (by simp;omega),List.getElem_take,List.getElem_take]
        · rw [List.getElem_append_right (by simp;omega),List.getElem_ofFn,List.getElem_take,
            List.getElem_ofFn,Function.comp_apply]
          apply congrArg v
          apply Fin.ext
          rw [Composition.coe_embedding]
          change c.sizeUpTo i + (k - ((List.ofFn v).take (c.sizeUpTo i)).length) = k
          rw [List.length_take,List.length_ofFn]
          omega
  have e := h c.length le_rfl
  rw [List.take_of_length_le (by simp [l]),c.sizeUpTo_length,List.take_of_length_le (by simp)] at e
  exact e
end Q473Plus.Exact
