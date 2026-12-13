import MultDefs
import MultExcessScale
open MeasureTheory Set
open scoped ENNReal
namespace Multiples

theorem excess {S : Set ℝ} (h : Admissible S) :
    volume (S \ exchange (27/4)) ≤ volume (S \ equalitySet) +
    (1/4+1/3) * volume (Ioc (20/3) (27/4) \ S) + 3/2 * volume (Ioc (9/2) (14/3) \ S) := by
  let E : Set ℝ := {9/4,8/3,3,5,27/4}
  have ez : volume E = 0 := by
    have ef : E.Finite := by unfold E; simp
    exact ef.countable.measure_zero _
  apply le_trans _ (scale_excess (S \ equalitySet) (Ioc (20/3) (27/4) \ S)
    (Ioc (9/2) (14/3) \ S))
  have bound (A B : Set ℝ) (sub : A ⊆ B ∪ E) : volume A ≤ volume B :=
    (measure_mono sub).trans ((measure_union_le B E).trans (by rw [ez,add_zero]))
  apply bound
  rintro y ⟨ys, ne⟩
  by_cases e : y ∈ E
  · exact Or.inr e
  left
  by_cases u : y ∈ equalitySet
  swap
  · exact Or.inl (Or.inl ⟨ys,u⟩)
  simp only [E,Set.mem_insert_iff,Set.mem_singleton_iff] at e
  push Not at e
  simp only [equalitySet,mem_union,mem_Ioc] at u
  have out : ¬ y ∈ interval (27/4) := fun yi => ne (Or.inr yi)
  simp only [interval, min_self, mem_Ioo] at out
  by_cases high : 27/4 < y
  · right
    have upper : y ≤ 7 := by rcases u with (((a|a)|a)|a)|a <;> linarith [a.2]
    refine ⟨⟨by linarith, by linarith⟩,fun hy => ?_⟩
    have eq := h (y/3) (by linarith) 3 2 (by decide) (by decide)
      (by convert ys using 1; norm_num; ring)
      (by convert hy using 1; norm_num; ring)
    exact (by decide : (3:ℕ) ≠ 2) eq
  have low : y ≤ 20/3 := le_of_not_gt fun hy => out ⟨hy,lt_of_le_of_ne (le_of_not_gt high) e.2.2.2.2⟩
  have base : y ∈ baseSet := by
    simp only [baseSet, mem_union, mem_Ioo]
    rcases u with (((a|a)|a)|a)|a
    · exact Or.inl (Or.inl ⟨a.1,lt_of_le_of_ne a.2 e.1⟩)
    · exact Or.inl (Or.inr ⟨a.1,by linarith [a.2]⟩)
    · exact Or.inl (Or.inr ⟨by linarith [a.1],lt_of_le_of_ne a.2 e.2.2.1⟩)
    · exact Or.inr ⟨a.1,lt_of_le_of_ne a.2 e.2.2.2.1⟩
    · exact (not_lt_of_ge low a.1).elim
  left; right
  unfold exchange at ne
  rw [mem_union] at ne
  have rem := (not_or.mp ne).1
  simp only [mem_sdiff, base, true_and, not_not, mem_union, mem_Ioo, min_self] at rem
  rcases rem with (a|a)|a
  · left
    refine ⟨⟨by linarith [a.1],by linarith [a.2]⟩,fun hy => ?_⟩
    have eq := h y (by linarith [a.1]) 1 4 (by decide) (by decide)
      (by simpa using ys) (by simpa using hy)
    exact (by decide : (1:ℕ) ≠ 4) eq
  · right
    refine ⟨⟨by linarith [a.1],by linarith [a.2]⟩,fun hy => ?_⟩
    have eq := h y (by linarith [a.1]) 1 3 (by decide) (by decide)
      (by simpa using ys) (by simpa using hy)
    exact (by decide : (1:ℕ) ≠ 3) eq
  · rcases u with (((b|b)|b)|b)|b <;> linarith [a.1,a.2,b.1,b.2]

#print axioms excess
end Multiples


