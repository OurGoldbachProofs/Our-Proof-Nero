import Q484.Smooth.GlobalSubboxBound

namespace Q484.Smooth
open Q484.Corners
variable {α β : Type} {d k N J : ℕ}
  (e : Fin k ≃ α × β × Fin d) (side : ℕ)

theorem subboxOrigin_eq (i j : (α × β → JetIndex d J) × (Fin k → Fin N))
    (h : i.1 = j.1) (hf : ∀ r, (i.2 r).val / side = (j.2 r).val / side) :
    subboxOrigin e side i = subboxOrigin e side j := by
  funext a
  have hi := Nat.mod_add_div (i.2 (e.symm a)).val side
  have hj := Nat.mod_add_div (j.2 (e.symm a)).val side
  rw [hf] at hi
  unfold subboxOrigin
  rw [h]
  omega

end Q484.Smooth
