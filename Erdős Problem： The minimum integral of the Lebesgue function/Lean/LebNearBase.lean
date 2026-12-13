import LebBase
open Real MeasureTheory Filter
open scoped Real BigOperators
noncomputable section
namespace Leb
variable {n : ℕ}

def G (x : Fin n → ℝ) (t s : ℝ) : ℂ :=
  F x (cis (-(t/2)) * s) / F x (cis (t/2) * s)

def J (x : Fin n → ℝ) (t : ℝ) : ℂ :=
  (1/2:ℂ) * ∫ s in (0:ℝ)..1, (((1-s^2)/s^2:ℝ):ℂ) * ((G x t s + G x t (-s))/2-1)
end Leb
