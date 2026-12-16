import Mathlib

namespace Q484.Scales
noncomputable section

def X (m : ℕ) : ℝ := Real.logb 2 m
def auxU (k m : ℕ) : ℕ := ⌈(X m)^(10*k)⌉₊
def smoothR (m : ℕ) : ℝ := (2:ℝ)^((Real.logb 2 (X m))^2)
def jetOrder (m : ℕ) : ℕ := ⌈(m:ℝ) * smoothR m ^ 40⌉₊
def precision (a : ℝ) (m D : ℕ) : ℝ := (m:ℝ)*(D:ℝ)^(2*a)

theorem smoothR_pos (m : ℕ) : 0 < smoothR m := by unfold smoothR; positivity

end
end Q484.Scales
