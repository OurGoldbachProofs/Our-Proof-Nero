import Q484.Compression.GridCoset

namespace Q484.Compression
variable {γ ι : Type*} [Fintype γ] [Fintype ι] [DecidableEq ι]
    {N : ℕ} [NeZero N] (H : AddSubgroup (ι → ZMod N)) [Fintype H]

theorem grid_label_dot (v : ι → ℤ) (t : H) :
    ZMod.stdAddChar (∑ i, (v i : ZMod N) * t.val i) = gridLabel H v t := by
  change ZMod.stdAddChar (∑ i, (v i : ZMod N) * t.val i) =
    ∏ i, ZMod.stdAddChar ((v i : ZMod N) * t.val i)
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

theorem grid_ambient_character (v : γ → ι → ℤ) (x : γ → ℤ) (a : γ → ZMod N) (t : H) :
    (∏ g, ZMod.stdAddChar (a g + ∑ i, (v g i : ZMod N) * t.val i) ^ x g) =
      (∏ g, ZMod.stdAddChar (a g) ^ x g) * gridLabel H (directionDelta v x) t := by
  rw [gridLabel_directionDelta, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [AddChar.map_add_eq_mul, grid_label_dot H (v g) t, mul_zpow]

end Q484.Compression
