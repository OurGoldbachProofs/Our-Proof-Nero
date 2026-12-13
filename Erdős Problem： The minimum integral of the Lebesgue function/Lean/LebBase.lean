import Mathlib
open Real MeasureTheory Filter
open scoped Real BigOperators
noncomputable section
namespace Leb
variable {n : ℕ}
def Good (x : Fin n → ℝ) : Prop := Function.Injective x ∧ ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1
def Interior (x : Fin n → ℝ) : Prop := Function.Injective x ∧ ∀ j, x j ∈ Set.Ioo (-1 : ℝ) 1
def basis (x : Fin n → ℝ) (j : Fin n) (y : ℝ) :=
  ∏ k ∈ Finset.univ.erase j, (y - x k) / (x j - x k)
def lebesgue (x : Fin n → ℝ) (y : ℝ) := ∑ j, |basis x j y|
def integral (x : Fin n → ℝ) := ∫ y in (-1 : ℝ)..1, lebesgue x y
def minimum (n : ℕ) := sInf {u : ℝ | ∃ x : Fin n → ℝ, Good x ∧ integral x = u}
def angle (n : ℕ) (j : Fin n) : ℝ := ((j.val : ℝ) + 1/2) * π / n
def zeros (n : ℕ) : Fin n → ℝ := fun j => Real.cos (angle n j)
def constant : ℝ := 16 / π ^ 2 * ∑' k : ℕ,
  (Real.eulerMascheroniConstant + Real.log (2 * (k + 1 : ℝ))) / (4 * (k + 1 : ℝ)^2 - 1)
def mainTerm (n : ℕ) : ℝ := 8 / π ^ 2 * Real.log n + constant
def rate (n : ℕ) : ℝ := Real.log n ^ 2 / n
def nodal (x : Fin n → ℝ) (y : ℝ) := (2 : ℝ) ^ (n-1) * ∏ j, (y - x j)
def p (x : Fin n → ℝ) (t : ℝ) := nodal x (Real.cos t)
def phi (x : Fin n → ℝ) (j : Fin n × Bool) :=
  if j.2 then Real.arccos (x j.1) else -Real.arccos (x j.1)
def cis (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)
def F (x : Fin n → ℝ) (z : ℂ) := ∏ j : Fin n × Bool, (z - cis (phi x j))
def w (t : ℝ) := |Real.sin t|
def a (t : ℝ) := w (t/2)
def h (n : ℕ) := 10 * Real.log n / n
def r (n : ℕ) := Real.exp (-h n)
def delta (M : ℝ) (n : ℕ) := Real.sqrt (M * h n * Real.log n)
def g (d y : ℝ) := 4*d^4 / ((y^2+d^2)*(y^2+4*d^2))
def density (x : Fin n → ℝ) (t : ℝ) := |Real.sin t * p x t|
def atom (x : Fin n → ℝ) (j : Fin n × Bool) :=
  w (phi x j) / |deriv (p x) (phi x j)|
def massA (x : Fin n → ℝ) := ∫ t in (-π)..π, density x t
def massB (x : Fin n → ℝ) := ∑ j, atom x j
def poisson (ρ t : ℝ) := (1-ρ^2)/(1-2*ρ*Real.cos t+ρ^2)
def smooth (ρ : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  (1 / (2*π)) * ∫ s in (-π)..π, poisson ρ (t-s) * f s
def smoothA (x : Fin n → ℝ) := smooth (r n) (density x)
def smoothB (x : Fin n → ℝ) (t : ℝ) :=
  (1 / (2*π)) * ∑ j, poisson (r n) (t-phi x j) * atom x j
def kernel (d y z : ℝ) := (y*z+d^2)/(2*(y^2+d^2)*(z^2+d^2))
def K (d t s : ℝ) :=
  (4*kernel d (a (t-s)) (a (t+s)) - kernel (2*d) (a (t-s)) (a (t+s))) / 3
def paired (x : Fin n → ℝ) (f : ℝ → ℝ → ℝ) :=
  ∑ j, atom x j * ∫ t in (-π)..π, density x t * f t (phi x j)
def far (d : ℝ) (x : Fin n → ℝ) := (1/4:ℝ) * paired x (K d)
def quotient (x : Fin n → ℝ) (j : Fin n × Bool) (t : ℝ) :=
  p x (phi x j + t) / deriv (p x) (phi x j)
def reflected (x : Fin n → ℝ) (t : ℝ) :=
  ∑ j, |w (phi x j + t/2) - a t| * |quotient x j t|
def near (d : ℝ) (x : Fin n → ℝ) :=
  (1/4:ℝ) * ∫ t in (-π)..π, g d (a t) / a t * reflected x t
end Leb
