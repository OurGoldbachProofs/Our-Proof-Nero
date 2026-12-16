import Q484.Smooth.ShiftLetters

namespace Q484.Corners
open Q484.Smooth

def subboxBad (N side : ℕ) [NeZero N] (b : ℤ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N => (cyclicIndex i b).val / side ≠ i.val / side

private theorem subboxBad_nonpos (N side : ℕ) [NeZero N] (b : ℤ)
    (hs : 0 < side) (hn : side ≤ N) (hb : b ≤ 0) :
    (subboxBad N side b).card * side ≤ N * (2 * b.natAbs) := by
  have hh (i : Fin N) (hi : i ∈ subboxBad N side b) : i.val % side < b.natAbs := by
    by_contra! he
    have hmod := Nat.mod_add_div i.val side
    have hlt := Nat.mod_lt i.val hs
    have hzero : 0 ≤ (i.val : ℤ) + b := by omega
    have htop : (i.val : ℤ) + b < N := by omega
    have hv : (cyclicIndex i b).val = ((i.val : ℤ) + b).toNat := by
      change (((i.val : ℤ) + b) % (N : ℤ)).toNat = _
      rw [Int.emod_eq_of_lt hzero htop]
    apply (Finset.mem_filter.mp hi).2
    rw [hv]
    apply Nat.le_antisymm
    · exact Nat.div_le_div_right (by omega)
    · apply (Nat.le_div_iff_mul_le hs).mpr
      rw [Nat.mul_comm]
      omega
  have hc : (subboxBad N side b).card ≤
      ((Finset.range (N / side + 1)) ×ˢ (Finset.range b.natAbs)).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin N => (i.val / side, i.val % side))
    · intro i hi
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)), Finset.mem_range.mpr (hh i hi)⟩
    · intro i _ j _ h
      have hq : i.val / side = j.val / side := congrArg Prod.fst h
      have hr : i.val % side = j.val % side := congrArg Prod.snd h
      apply Fin.ext
      rw [← Nat.mod_add_div i.val side, hq, hr, Nat.mod_add_div]
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hc
  have hsize : (N / side + 1) * side ≤ N * 2 := by
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self N side
    omega
  calc
    _ ≤ ((N / side + 1) * b.natAbs) * side := Nat.mul_le_mul_right _ hc
    _ = ((N / side + 1) * side) * b.natAbs := by ring
    _ ≤ N * 2 * b.natAbs := Nat.mul_le_mul_right _ hsize
    _ = _ := Nat.mul_assoc _ _ _

/-- Reverse a positive shift to count only the initial strip in each box. -/
theorem subboxBad_bound (N side : ℕ) [NeZero N] (b : ℤ) (hs : 0 < side) (hn : side ≤ N) :
    (subboxBad N side b).card * side ≤ N * (2 * b.natAbs) := by
  by_cases hb : b ≤ 0
  · exact subboxBad_nonpos N side b hs hn hb
  have hc : (subboxBad N side b).card ≤ (subboxBad N side (-b)).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin N => cyclicIndex i b)
    · intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [cyclicIndex_cancel]
      exact Ne.symm (Finset.mem_filter.mp hi).2
    · intro i _ j _ h
      simpa only [cyclicIndex_cancel] using congrArg (fun z => cyclicIndex z (-b)) h
  refine (Nat.mul_le_mul_right side hc).trans ?_
  simpa only [Int.natAbs_neg] using subboxBad_nonpos N side (-b) hs hn (by omega)

end Q484.Corners
