import Q473Plus.Exact.CompositionBlocks
namespace Q473Plus.Exact
open Finset
variable {A : Type*} [NormedRing A]

theorem pieces_power (f : ℕ → A) (k n : ℕ) :
    (∑ c ∈ pieces n k, (c.blocks.map f).prod) = logPower f k n := by
  induction k generalizing n with
  | zero =>
    by_cases h : n = 0
    · subst n
      have e : pieces 0 0 = {Composition.ones 0} := by
        ext c
        rw [Composition.eq_ones_iff_le_length.mpr (Nat.zero_le c.length)]
        simp [pieces]
      rw [e,Finset.sum_singleton]
      simp [logPower,Composition.ones]
    · have e : pieces n 0 = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro c hc
        have hl := (mem_filter.mp hc).2
        have hb : c.blocks = [] := List.length_eq_zero_iff.mp hl
        exact h (by simpa [hb] using c.blocks_sum.symm)
      simp [e,logPower,h]
  | succ k ih =>
    rw [pieces_step,logPower,orderedConvolution,cuts,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ij _
    rw [ih]
    by_cases h : ij.2 = 0
    · simp [h,positivePart]
    · simp [Nat.pos_of_ne_zero h,positivePart,h]
end Q473Plus.Exact
