import Mathlib
open Finset
open scoped Classical
namespace Gaps.Sieve
noncomputable section

def crtEntry (p h x : ℕ) : ℝ :=
  if p ∣ x + h then -1 else ((p:ℝ)-1)⁻¹

variable {K : ℕ}

def crtFactor (H d : Fin K → ℕ) (n : ℕ) : ℝ :=
  ∏ i, ∏ p ∈ (d i).primeFactors, crtEntry p (H i) n

def crtLocal (H : Fin K → ℕ) (primeShift : Option ℕ) (p : ℕ)
    (S T : Finset (Fin K)) : ℝ :=
  (∑ x ∈ range p, if (∀ a ∈ primeShift, ¬ p ∣ x+a) then
    (∏ i ∈ S, crtEntry p (H i) x) * (∏ i ∈ T, crtEntry p (H i) x) else 0) /
    (if primeShift.isSome then (p:ℝ)-1 else p)

def crtIndices (d : Fin K → ℕ) (p : ℕ) : Finset (Fin K) :=
  univ.filter fun i => p ∣ d i

def crtProd (H : Fin K → ℕ) (primeShift : Option ℕ)
    (z : (Fin K → ℕ) × (Fin K → ℕ)) (p x : ℕ) : ℝ :=
  if (∀ a ∈ primeShift, ¬ p ∣ x+a) then
    (∏ i ∈ crtIndices z.1 p, crtEntry p (H i) x) *
    (∏ i ∈ crtIndices z.2 p, crtEntry p (H i) x) else 0
end
end Gaps.Sieve
