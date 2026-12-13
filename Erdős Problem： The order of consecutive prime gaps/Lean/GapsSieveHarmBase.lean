import Mathlib
open Finset Filter
namespace Gaps.Sieve
noncomputable section
def support (W X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun d => Squarefree d ∧ d.Coprime W)
def mass (W X : ℕ) : ℝ := ∑ d ∈ support W X, (d.totient:ℝ)⁻¹
end
end Gaps.Sieve
