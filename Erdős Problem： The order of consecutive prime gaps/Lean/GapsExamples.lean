import GapsBase
import GapsDenExample
import GapsFacExample
import GapsAppPerm
import GapsReduction

namespace Gaps

/-- The two overlapping windows in Figure 1, from the same five consecutive primes. -/
theorem first_windows :
    Realizes 113 ![14,4,6] ∧ Realizes 127 ![4,6,2] ∧
    ∃ π σ : Equiv.Perm (Fin 3),
      HasOrder ![14,4,6] π ∧ HasOrder ![4,6,2] σ ∧
      (π 0,π 1,π 2) = (2,0,1) ∧ (σ 0,σ 1,σ 2) = (1,2,0) := by
  let P : Fin 5 → ℕ := ![113,127,131,137,139]
  have prime : ∀ i, Nat.Prime (P i) := by unfold P; decide
  have mono : StrictMono P := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +revert
  have adjacent (i : Fin 4) (t : ℕ) (l : P i.castSucc < t) (u : t < P i.succ) :
      ¬ t.Prime := by
    fin_cases i <;> norm_num [P] at l u <;> interval_cases t <;> decide
  refine ⟨⟨fun i => P i.castSucc,rfl,fun i j lt => mono lt,fun i => prime _,?_,?_⟩,
    ⟨fun i => P i.succ,rfl,fun i j lt => mono (Fin.succ_lt_succ_iff.mpr lt),fun i => prime _,?_,?_⟩,?_⟩
  · intro i
    fin_cases i <;> unfold P <;> decide
  · intro i
    exact adjacent i.castSucc
  · intro i
    fin_cases i <;> unfold P <;> decide
  · intro i
    exact adjacent i.succ
  · let π : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
    refine ⟨π,π.symm,?_,?_,?_,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> decide +revert
    · intro i j
      fin_cases i <;> fin_cases j <;> decide +revert
    · unfold π; decide
    · unfold π; decide

theorem Sieve.Estimates.more_than_minimum (h : Sieve.Estimates) {k : ℕ} (hk : 3 ≤ k) :
    ∃ D, GapsApp.Growth D ∧ (∀ j, GapsApp.Dense (GapsApp.good D j)) ∧
      (GapsApp.permRecurrent D k).ncard < F k ∧ (GapsApp.permOccurs D k).ncard < F k := by
  obtain ⟨D,g,ds,he⟩ := GapsApp.comparison_perm.2
  have low := h.linear hk
  refine ⟨D,g,ds,?_⟩
  rw [(he k).1,(he k).2,if_neg (by omega : k ≠ 2)]
  omega

#print axioms first_windows
#print axioms Sieve.Estimates.more_than_minimum
end Gaps
