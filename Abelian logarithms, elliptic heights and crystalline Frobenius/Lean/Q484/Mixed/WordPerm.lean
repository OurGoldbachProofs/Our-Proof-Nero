import Q484.Readout.CollectWords

namespace Q484.Mixed
open Q484.Readout

theorem count_ofFn_wordIndex {d n : ℕ} (w : Fin n → Fin d) (i : Fin d) :
    (List.ofFn w).count i = wordIndex ⟨n, w⟩ i := by
  unfold wordIndex
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ, List.count_cons, ih]
    simp [Nat.add_comm]

theorem wordIndex_perm {d n m : ℕ} (w : Fin n → Fin d) (w' : Fin m → Fin d)
    (h : wordIndex ⟨n, w⟩ = wordIndex ⟨m, w'⟩) :
    (List.ofFn w).Perm (List.ofFn w') := by
  apply List.perm_iff_count.mpr
  intro i
  rw [count_ofFn_wordIndex, count_ofFn_wordIndex, h]

end Q484.Mixed
