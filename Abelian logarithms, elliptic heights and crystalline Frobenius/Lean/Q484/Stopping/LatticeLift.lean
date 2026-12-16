import Mathlib

namespace Q484.Stopping

variable {κ : Type*} {N : ℕ} [NeZero N]

def latticeLift (f : Multiplicative (κ → ZMod N)) : κ → ℤ :=
  fun i => (f.toAdd i).val

theorem latticeLift_cast (f : Multiplicative (κ → ZMod N)) (i : κ) :
    (latticeLift f i : ZMod N) = f.toAdd i := by
  simp [latticeLift]

theorem latticeLift_injective :
    Function.Injective (latticeLift (κ := κ) (N := N)) := by
  intro f g e
  apply Multiplicative.toAdd.injective
  funext i
  rw [← latticeLift_cast f i, ← latticeLift_cast g i, e]

theorem latticeLift_diff_lt (f g : Multiplicative (κ → ZMod N)) (i : κ) :
    |(latticeLift f - latticeLift g) i| < (N : ℤ) := by
  rw [Pi.sub_apply, abs_lt]
  unfold latticeLift
  have hf := (f.toAdd i).val_lt
  have hg := (g.toAdd i).val_lt
  omega

end Q484.Stopping

