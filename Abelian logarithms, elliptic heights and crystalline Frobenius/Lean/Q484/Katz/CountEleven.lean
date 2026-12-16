import Q484.Katz.IntegralEleven

namespace Q484.Katz
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def pointCount11 (a b : ZMod 11) : ℕ :=
  1 + ((Finset.univ : Finset (ZMod 11 × ZMod 11)).filter
    (fun P => P.2 ^ 2 = 4 * P.1 ^ 3 - a * P.1 - b)).card

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem count_reduction (z : ℤ_[11]) :
    pointCount11 (PadicInt.toZMod (integralG₂ z)) (PadicInt.toZMod (integralG₃ z)) = 14 := by
  rw [integralG₂_mod,integralG₃_mod]
  decide +kernel

theorem trace_reduction (z : ℤ_[11]) :
    11 + 1 - (pointCount11 (PadicInt.toZMod (integralG₂ z))
      (PadicInt.toZMod (integralG₃ z)) : ℤ) = -2 := by
  rw [count_reduction]
  norm_num

end Q484.Katz
