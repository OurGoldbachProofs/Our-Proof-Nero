import Mathlib

namespace Q484.Stopping

/-- Coordinate reduction from residues modulo N to residues modulo a divisor. -/
def residueMap (κ : Type) {N l : ℕ} (h : l ∣ N) :
    (κ → ZMod N) →+ (κ → ZMod l) where
  toFun v i := ZMod.castHom h (ZMod l) (v i)
  map_zero' := by funext i; exact map_zero (ZMod.castHom h (ZMod l))
  map_add' v w := by funext i; exact map_add (ZMod.castHom h (ZMod l)) (v i) (w i)

theorem residueMap_cast (κ : Type) {N l : ℕ} (h : l ∣ N) (v : κ → ℤ) :
    residueMap κ h (fun i => (v i : ZMod N)) = fun i => (v i : ZMod l) := by
  funext i
  exact map_intCast (ZMod.castHom h (ZMod l)) (v i)

theorem residueMap_surjective (κ : Type) {N l : ℕ} (h : l ∣ N) :
    Function.Surjective (residueMap κ h) := by
  intro y
  choose v hv using fun i => ZMod.intCast_surjective (y i)
  exact ⟨fun i => (v i : ZMod N), (residueMap_cast κ h v).trans (funext hv)⟩

end Q484.Stopping
