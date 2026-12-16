import Q484.Corners.SubboxCount
import Q484.Smooth.ShiftLetters

namespace Q484.Corners
open Q484.Smooth
variable {k : ℕ} (N side : ℕ) [NeZero N] (b : Fin k → ℤ)

def subboxBadRows : Finset (Fin k → Fin N) :=
  Finset.univ.biUnion fun r =>
    Finset.univ.filter fun j : Fin k → Fin N => j r ∈ subboxBad N side (b r)

theorem mem_subboxBadRows (j : Fin k → Fin N) :
    j ∈ subboxBadRows N side b ↔
      ∃ r, (shiftLetters N b j r).val / side ≠ (j r).val / side := by
  simp only [subboxBadRows, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, subboxBad] <;> rfl

private theorem coordinate_card (r : Fin k) (s : Finset (Fin N)) :
    (Finset.univ.filter fun j : Fin k → Fin N => j r ∈ s).card * N ≤
      Fintype.card (Fin k → Fin N) * s.card := by
  let T := Finset.univ.filter fun j : Fin k → Fin N => j r ∈ s
  let enc : ↥T × Fin N → (Fin k → Fin N) × ↥s :=
    fun p => (Function.update p.1.val r p.2, ⟨p.1.val r, (Finset.mem_filter.mp p.1.property).2⟩)
  have hinj : Function.Injective enc := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have hu : Function.update i.val r x = Function.update j.val r y := congrArg Prod.fst h
    have hr : i.val r = j.val r := congrArg (fun z => z.2.val) h
    apply Prod.ext
    · apply Subtype.ext
      funext t
      by_cases ht : t = r
      · subst t
        exact hr
      · simpa [ht] using congrFun hu t
    · simpa using congrFun hu r
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, T] using
    Fintype.card_le_of_injective enc hinj

theorem subboxBadRows_bound (hs : 0 < side) (hn : side ≤ N) :
    (subboxBadRows N side b).card * side ≤
      Fintype.card (Fin k → Fin N) * (2 * ∑ r, (b r).natAbs) := by
  unfold subboxBadRows
  refine (Nat.mul_le_mul_right side Finset.card_biUnion_le).trans ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  apply Nat.le_of_mul_le_mul_right _ (hs.trans_le hn)
  rw [mul_right_comm, mul_assoc (Fintype.card (Fin k → Fin N)) (2 * (b r).natAbs) N, mul_comm (2 * (b r).natAbs) N]
  exact (Nat.mul_le_mul_right side (coordinate_card N r (subboxBad N side (b r)))).trans
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (subboxBad_bound N side (b r) hs hn))

end Q484.Corners
