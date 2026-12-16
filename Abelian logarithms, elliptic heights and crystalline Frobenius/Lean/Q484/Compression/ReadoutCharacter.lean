import Q484.Readout.GridPhase
import Q484.Compression.DualGrid

namespace Q484.Compression
open Q484.Readout

theorem readout_character {R : Type} [Fintype R] [DecidableEq R]
    {N : ℕ} [NeZero N] (x : R → ℤ) (t : R → ZMod N) :
    Complex.exp (fourierLift (finitePairing t) x) =
      gridCharacter (fun i => (x i : ZMod N)) t := by
  rw [fourierLift_exp, ← ZMod.toCircle_apply, ← ZMod.stdAddChar_apply]
  change ZMod.stdAddChar (∑ i, (x i : ZMod N) * t i) =
    ∏ i, ZMod.stdAddChar ((x i : ZMod N) * t i)
  induction (Finset.univ : Finset R) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

end Q484.Compression
