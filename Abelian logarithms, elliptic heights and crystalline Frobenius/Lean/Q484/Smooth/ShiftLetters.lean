import Q484.Smooth.TensorShift

namespace Q484.Smooth

variable {R : Type*} {N : ℕ} [NeZero N]

theorem cyclicIndex_cancel (i : Fin N) (u : ℤ) :
    cyclicIndex (cyclicIndex i u) (-u) = i := by
  have hn : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have he : ((cyclicIndex i u).val : ℤ) = ((i.val : ℤ) + u) % N :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hn)
  apply Fin.ext
  change ((((cyclicIndex i u).val : ℤ) + -u) % (N : ℤ)).toNat = i.val
  rw [he, Int.add_emod _ (-u), Int.emod_emod, ← Int.add_emod, add_neg_cancel_right,
    Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

def shiftLetters (N : ℕ) [NeZero N] (u : R → ℤ) : Equiv.Perm (R → Fin N) where
  toFun i r := cyclicIndex (i r) (u r)
  invFun i r := cyclicIndex (i r) (-(u r))
  left_inv i := funext fun r => cyclicIndex_cancel (i r) (u r)
  right_inv i := by
    funext r
    simpa only [neg_neg] using cyclicIndex_cancel (i r) (-(u r))

theorem shiftLetters_symm (u : R → ℤ) :
    (shiftLetters N u).symm = shiftLetters N (-u) := by
  exact Equiv.ext fun _ => rfl

variable [Fintype R] [DecidableEq R]

theorem shiftLetters_inside (u : R → ℤ) (i : R → Fin N)
    (hi : i ∉ crossingRows N u) (r : R) :
    ((shiftLetters N u i r).val : ℤ) = (i r).val + u r := by
  have hb : ¬ ((i r).val + u r < 0 ∨ (N : ℤ) ≤ (i r).val + u r) :=
    fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, h⟩)
  change ((((i r).val + u r) % (N : ℤ)).toNat : ℤ) = _
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_of_nonneg (by omega)]

theorem tensorCyclicShift_letters (u : R → ℤ) (i j : R → Fin N) :
    tensorCyclicShift N u i j = if shiftLetters N u i = j then 1 else 0 := rfl

end Q484.Smooth
