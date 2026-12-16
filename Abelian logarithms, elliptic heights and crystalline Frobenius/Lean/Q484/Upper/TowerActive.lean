import Q484.Upper.TowerAlphabet
import Q484.Smooth.GlobalShiftActive

namespace Q484.Upper
open Q484.Smooth
open scoped Classical

theorem towerLetter_active {T : Type} {k r : ℕ} (slot : T → Fin k ↪ Fin r)
    (t : T) (f : Fin k → ℤ) :
    towerLetter slot (t, Sum.inl f) = Sum.inl (activeShift (slot t) f) := by
  change Sum.inl (Function.extend (slot t) f (fun _ => 0)) = _
  apply congrArg Sum.inl
  funext i
  by_cases hi : ∃ j, slot t j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [(slot t).injective.extend_apply, activeShift_apply]
  · rw [Function.extend_apply' _ _ _ hi]
    exact (activeShift_rest (slot t) f ⟨i,hi⟩).symm

theorem towerShift_active {T : Type} {k r : ℕ} (slot : T → Fin k ↪ Fin r)
    (m : ℕ) (t : T) (f : Fin k → ℤ) (hf : ∀ i, (f i).natAbs ≤ m) :
    towerShift slot m (t, Sum.inl f) = activeShift (slot t) f :=
  towerShift_eq slot m (t, Sum.inl f) hf _ (towerLetter_active slot t f)

end Q484.Upper
