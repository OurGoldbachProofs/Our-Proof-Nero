import LebBase
open Real MeasureTheory
open scoped Real
noncomputable section
namespace Leb

def smoothC (ρ : ℝ) (f : ℝ → ℂ) (t : ℝ) :=
  (1 / (2*π) : ℝ) • ∫ s in (-π)..π, poisson ρ (t-s) • f s

def inverseStep (h : ℝ) (f : ℂ → ℂ) (t : ℝ) : ℂ :=
  f (t+h*Complex.I) + f (t-h*Complex.I) -
    smoothC (Real.exp (-h)) (fun x => f x) t

def inversePair (h : ℝ) (f : ℂ → ℂ → ℂ) (t s : ℝ) : ℂ :=
  inverseStep h (fun z => inverseStep h (f z) s) t

end Leb
