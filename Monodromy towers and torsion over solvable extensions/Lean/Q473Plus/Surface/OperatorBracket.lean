import Q473Plus.Surface.RationalFrame
import Q473Plus.Surface.ActualLog

namespace Q473Plus.Surface
variable {p : ℕ} [Fact p.Prime]

noncomputable def opProduct (p : ℕ) [Fact p.Prime] :
    SurfaceEnd p →ₗ[ℤ_[p]] SurfaceEnd p →ₗ[ℤ_[p]] SurfaceEnd p :=
  LinearMap.mk₂ ℤ_[p] (fun x y : SurfaceEnd p => x*y)
    add_mul (by
      intro c x y
      apply ContinuousLinearMap.ext
      intro v
      rfl) mul_add (by
      intro c x y
      apply ContinuousLinearMap.ext
      intro v
      exact map_smul x (c : ℚ_[p]) (y v))

noncomputable def opBracket (p : ℕ) [Fact p.Prime] :
    SurfaceEnd p →ₗ[ℤ_[p]] SurfaceEnd p →ₗ[ℤ_[p]] SurfaceEnd p :=
  LinearMap.mk₂ ℤ_[p] (fun x y : SurfaceEnd p => opProduct p x y - opProduct p y x)
    (by intro x y z; simp only [map_add,LinearMap.add_apply]; abel)
    (by intro a x y; simp only [map_smul,LinearMap.smul_apply,smul_sub])
    (by intro x y z; simp only [map_add,LinearMap.add_apply]; abel)
    (by intro a x y; simp only [map_smul,LinearMap.smul_apply,smul_sub])

theorem opBracket_jacobi (x y z : SurfaceEnd p) :
    opBracket p x (opBracket p y z) =
      opBracket p (opBracket p x y) z + opBracket p y (opBracket p x z) := by
  change x*(y*z-z*y)-(y*z-z*y)*x =
    ((x*y-y*x)*z-z*(x*y-y*x)) + (y*(x*z-z*x)-(x*z-z*x)*y)
  simp only [mul_sub,sub_mul,mul_assoc]
  abel

theorem opBracket_integral (x y : Matrix (Fin 4) (Fin 4) ℤ_[p]) :
    opBracket p (rationalOperator p x) (rationalOperator p y) =
      rationalOperator p (matBracket ℤ_[p] x y) := by
  rw [matBracket_apply,map_sub,rationalOperator_mul,rationalOperator_mul]
  rfl

end Q473Plus.Surface


