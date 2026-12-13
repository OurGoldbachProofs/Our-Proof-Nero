import FullCopy

namespace E949.Ranked
noncomputable section
open scoped Classical

variable {ι α : Type} [LinearOrder α] [OrderBot α] (ht : ι → α) (pairRank : ι → ι → α)

/-- Store the rank of the two-element set as its pair label. This allows a
cross bound stated with the set rank to be used as a bound on the label. -/
def pairClosure (i k : ι) : α := rank ht pairRank {i,k}

theorem rank_pairClosure [Fintype ι] (D : Finset ι) :
    rank ht (pairClosure ht pairRank) D = rank ht pairRank D := by
  apply le_antisymm
  · unfold rank
    apply sup_le
    · exact le_sup_left
    apply Finset.sup_le
    intro i hi
    apply Finset.sup_le
    intro k hk
    by_cases ne : i = k
    · simp [ne]
    · simp only [if_neg ne]
      apply rank_mono ht pairRank
      intro j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact hi
      · exact hk
  · unfold rank
    apply sup_le
    · exact le_sup_left
    apply Finset.sup_le
    intro i hi
    apply Finset.sup_le
    intro k hk
    by_cases ne : i = k
    · simp [ne]
    · simp only [if_neg ne]
      have low : pairRank i k ≤ pairClosure ht pairRank i k :=
        pair_le_rank ht pairRank (D := {i,k}) (by simp) (by simp) ne
      exact low.trans (pair_le_rank ht (pairClosure ht pairRank) hi hk ne)

variable [Fintype ι]

theorem midRule_pairClosure (S : Set (ι → ℚ)) :
    MidRule ht (pairClosure ht pairRank) S ↔ MidRule ht pairRank S := by
  simp only [MidRule,rank_pairClosure]

theorem trigger_pairClosure (x y : ι → ℚ) :
    trigger ht (pairClosure ht pairRank) x y ↔ trigger ht pairRank x y := by
  simp only [trigger,rank_pairClosure]

section
variable {R W : Type} [Fintype R] [Fintype W]
    (h : (R ⊕ (W ⊕ W)) → α)
    (q : (R ⊕ (W ⊕ W)) → (R ⊕ (W ⊕ W)) → α)

theorem joined_pairClosure (x y : (R → ℚ) × (W → ℚ) × (W → ℚ)) :
    joined h (pairClosure h q) x y ↔ joined h q x y := by
  simp only [joined,trigger_pairClosure]

theorem aligned_pairClosure :
    aligned h (pairClosure h q) ↔ aligned h q := by
  simp only [aligned,rank_pairClosure]

theorem lowH_pairClosure (p : R → ℚ) (v : W → ℚ) (a : R → ℚ) :
    lowH h (pairClosure h q) p v a ↔ lowH h q p v a := by
  simp only [lowH,rank_pairClosure]
end

#print axioms rank_pairClosure
#print axioms lowH_pairClosure
end
end E949.Ranked

