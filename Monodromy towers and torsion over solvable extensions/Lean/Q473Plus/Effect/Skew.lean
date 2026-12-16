import Mathlib
namespace Q473Plus.Effect.Coleman

variable {R : Type*} [Ring R] [StarRing R]

def skew (z : R) : R × R →+ R × R where
  toFun x := (z*x.2, -(star z*x.1))
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_comm]

theorem skew_stable (L : Subring R) (hs : ∀ z ∈ L, star z ∈ L)
    (z : L) (x : R × R) (hx : x ∈ L.toAddSubgroup.prod L.toAddSubgroup) :
    skew z.val x ∈ L.toAddSubgroup.prod L.toAddSubgroup :=
  ⟨L.mul_mem z.property hx.2,L.neg_mem (L.mul_mem (hs _ z.property) hx.1)⟩

theorem skew_entry (z : R) : (skew z (0,1)).1 = z := mul_one _

theorem skew_adjoint (z : R) (x y : R × R) :
    star (skew z x).1 * y.1 + star (skew z x).2 * y.2 =
      -(star x.1 * (skew z y).1 + star x.2 * (skew z y).2) := by
  change star (z*x.2) * y.1 + star (-(star z*x.1)) * y.2 =
    -(star x.1 * (z*y.2) + star x.2 * (-(star z*y.1)))
  rw [star_mul, star_neg, star_mul, star_star, neg_mul, mul_neg, mul_assoc, mul_assoc]
  abel

end Q473Plus.Effect.Coleman
