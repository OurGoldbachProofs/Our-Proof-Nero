import Q484.Smooth.GlobalSubboxBound

namespace Q484.Upper
open Q484.Smooth Q484.Corners

theorem subboxOrigin_fixed {α β : Type} {d k N J : ℕ}
    (e : Fin k ≃ α × β × Fin d) (side : ℕ)
    (i j : (α × β → JetIndex d J) × (Fin k → Fin N)) (h : i.1 = j.1)
    (he : ∀ r, (i.2 r).val / side = (j.2 r).val / side) :
    subboxOrigin e side i = subboxOrigin e side j := by
  funext x
  unfold subboxOrigin
  rw [h]
  have a := Nat.mod_add_div (i.2 (e.symm x)).val side
  have b := Nat.mod_add_div (j.2 (e.symm x)).val side
  rw [he (e.symm x)] at a
  omega

end Q484.Upper
