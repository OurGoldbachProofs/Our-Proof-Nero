import Q484.Crystal.PlaneSpecialize

namespace Q484.Crystal
open MvPolynomial

variable {B : Type*} [CommRing B]

noncomputable def toMv : Polynomial B →+* MvPolynomial Bool B :=
  Polynomial.eval₂RingHom C (X false)

@[simp] theorem toMv_C (a : B) : toMv (Polynomial.C a) = C a := by
  simp [toMv]

@[simp] theorem toMv_X : toMv (Polynomial.X : Polynomial B) = X false := by
  simp [toMv]

/-- Reduction modulo the monic quadratic in the second coordinate, valid
over arbitrary coefficient rings and in both small characteristics. -/
theorem plane_div (W : WeierstrassCurve B) (T : MvPolynomial Bool B) :
    ∃ A D : Polynomial B, ∃ S : MvPolynomial Bool B,
      T = toMv A + toMv D * X true + planeEquation W * S := by
  induction T using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, 0, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨A,D,S,rfl⟩ := hp
    obtain ⟨A',D',S',rfl⟩ := hq
    refine ⟨A+A',D+D',S+S',?_⟩
    rw [map_add,map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨A,D,S,rfl⟩ := hp
    cases i
    · refine ⟨A * Polynomial.X, D * Polynomial.X, S * X false, ?_⟩
      rw [map_mul,map_mul,toMv_X]
      ring
    · refine ⟨D * (Polynomial.X ^ 3 + Polynomial.C W.a₂ * Polynomial.X ^ 2 +
        Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆),
        A - D * (Polynomial.C W.a₁ * Polynomial.X + Polynomial.C W.a₃),
        S * X true + toMv D, ?_⟩
      simp only [map_add, map_sub, map_mul, map_pow, toMv_C, toMv_X,
        planeEquation, planeCleared]
      ring

end Q484.Crystal
