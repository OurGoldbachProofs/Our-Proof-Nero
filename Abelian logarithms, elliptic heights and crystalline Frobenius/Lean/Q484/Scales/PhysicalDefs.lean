import Mathlib

namespace Q484.Scales

noncomputable def physicalK (P W₁ : ℝ) : ℕ := ⌈P⌉₊ + 6 * ⌈W₁⌉₊
noncomputable def physicalW (W : ℝ) : ℕ := ⌈W⌉₊ + 1

def physicalBase (U s k W₀ : ℕ) : ℕ :=
  U^380+2*(2*U^2)+k+W₀*U^100+3+5*U+(2*U^2)+(2*k+2*(2*U^2)+5)*(s+1)+k+2*(2*U^2)+6

def physicalLength (U s b k : ℕ) : ℕ :=
  b+k+1+U^100*((b+k+1)+s*((b+k+1)+(b+k+1))+(b+k+1))

end Q484.Scales
