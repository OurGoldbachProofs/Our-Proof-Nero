import Mathlib.Data.Finset.Sort

namespace SymReturns

theorem select (r q : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (h : r < ((Finset.range q).filter P).card) :
    ∃ m : ℕ, m < q ∧ P m ∧ ∃ j : Fin r → ℕ, StrictMono j ∧
      ∀ i, 0 < j i ∧ j i < q ∧ P (m+j i) := by
  let visits := (Finset.range q).filter P
  change r < visits.card at h
  let time := visits.orderEmbOfFin rfl
  have ht : ∀ i, time i < q ∧ P (time i) := by
    intro i
    obtain ⟨a,b⟩ := Finset.mem_filter.mp (visits.orderEmbOfFin_mem rfl i)
    exact ⟨Finset.mem_range.mp a,b⟩
  let start : Fin visits.card := ⟨0,by omega⟩
  let nextIndex (i : Fin r) : Fin visits.card := ⟨i.val + 1,by omega⟩
  have gt (i : Fin r) : time start < time (nextIndex i) :=
    time.strictMono (Fin.mk_lt_mk.mpr (Nat.succ_pos _))
  refine ⟨time start,(ht start).1,(ht start).2,fun i => time (nextIndex i) - time start,?_,?_⟩
  · intro i j hij
    have t : time (nextIndex i) < time (nextIndex j) :=
      time.strictMono (Fin.mk_lt_mk.mpr (Nat.succ_lt_succ hij))
    have := gt i
    dsimp only
    omega
  · intro i
    have := gt i
    obtain ⟨a,b⟩ := ht (nextIndex i)
    dsimp only
    exact ⟨by omega,by omega,by rwa [Nat.add_sub_of_le this.le]⟩

#print axioms select
end SymReturns
