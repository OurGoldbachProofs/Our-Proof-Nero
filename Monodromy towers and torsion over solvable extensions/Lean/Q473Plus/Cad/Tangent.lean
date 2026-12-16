import Mathlib

open Filter Topology

namespace Q473Plus.Cad

variable {k A : Type*} [NontriviallyNormedField k]
  [NormedRing A] [NormedAlgebra k A]

/-- Tangent to the commutator of a curve through the identity with a
fixed matrix, in a noncommutative normed algebra. -/
theorem commutator_tangent (f g : k → A) (X δ d : A)
    (hf : HasDerivAt f X (0 : k)) (hg : DifferentiableAt k g 0)
    (hf0 : f 0 = 1) (hg0 : g 0 = 1)
    (hi : ∀ᶠ t in 𝓝 (0 : k), f t * g t = 1) (hd : δ * d = 1) :
    HasDerivAt (fun t => f t * δ * g t * d) (X - δ * X * d) (0 : k) := by
  have hg' : HasDerivAt g (-X) (0 : k) := by
    have he : HasDerivAt (f * g) 0 (0 : k) :=
      (hasDerivAt_const (0 : k) (1 : A)).congr_of_eventuallyEq hi
    have hsum := (hf.mul hg.hasDerivAt).unique he
    rw [hf0, hg0, mul_one, one_mul] at hsum
    have hder : deriv g 0 = -X := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hsum)
    rw [← hder]
    exact hg.hasDerivAt
  have he := (((hf.mul_const δ).mul hg').mul_const d)
  rw [hg0, hf0, mul_one, one_mul, mul_neg, ← sub_eq_add_neg, sub_mul,
    mul_assoc X δ d, hd, mul_one] at he
  exact he

end Q473Plus.Cad
