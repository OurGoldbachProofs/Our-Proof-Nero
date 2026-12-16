import Q484.Smooth.Coordinate

namespace Q484.Smooth

variable {E I J : Type*} [Fintype I] [DecidableEq I]

@[simp] theorem coordOut_mul_apply (e : E ↪ I) (R : Matrix I J ℂ) (a : E) (j : J) :
    (coordOut e * R) a j = R (e a) j := by
  simp [Matrix.mul_apply, coordOut, ite_mul]

@[simp] theorem mul_coordIn_apply (e : E ↪ I) (L : Matrix J I ℂ) (j : J) (a : E) :
    (L * coordIn e) j a = L j (e a) := by
  simp [Matrix.mul_apply, coordIn, mul_ite]

end Q484.Smooth
