import Mathlib

namespace Q484.Crystal
open WeierstrassCurve.Affine

theorem trace_secant {L R : Type*} [Field L] [CommRing R] [Algebra L R]
    (V : WeierstrassCurve.Affine L) (u v : R) (g : R →ₐ[L] L)
    (h : v^2 + algebraMap L R V.a₁*u*v + algebraMap L R V.a₃*v =
      u^3 + algebraMap L R V.a₂*u^2 + algebraMap L R V.a₄*u + algebraMap L R V.a₆)
    (hn : V.Nonsingular (g u) (g v)) :
    ∃ a b : R, a * (u - algebraMap L R (g u)) + b * (v - algebraMap L R (g v)) = 0 ∧
      (g a ≠ 0 ∨ g b ≠ 0) := by
  let x := algebraMap L R (g u)
  let y := algebraMap L R (g v)
  let a := algebraMap L R V.a₁ * v - (u^2 + u*x + x^2 +
    algebraMap L R V.a₂ * (u + x) + algebraMap L R V.a₄)
  let b := v + y + algebraMap L R V.a₁ * x + algebraMap L R V.a₃
  refine ⟨a,b,?_,?_⟩
  · have he := congrArg g h
    simp only [map_add, map_mul, map_pow, g.commutes, Algebra.algebraMap_self_apply] at he
    have hf := congrArg (algebraMap L R) he
    simp only [map_add, map_mul, map_pow] at hf
    dsimp only [a,b,x,y]
    linear_combination h - hf
  · have ha : g a = V.a₁ * g v - (3 * (g u)^2 + 2 * V.a₂ * g u + V.a₄) := by
      simp only [a,x,map_sub,map_mul,map_add,map_pow,g.commutes,Algebra.algebraMap_self_apply]
      ring
    have hb : g b = 2 * g v + V.a₁ * g u + V.a₃ := by
      simp only [b,x,y,map_add,map_mul,g.commutes,Algebra.algebraMap_self_apply]
      ring
    rw [ha,hb]
    exact ((nonsingular_iff' ..).mp hn).2

end Q484.Crystal

