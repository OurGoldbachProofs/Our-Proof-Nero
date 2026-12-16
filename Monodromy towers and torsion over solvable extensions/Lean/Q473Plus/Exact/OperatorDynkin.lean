import Q473Plus.Exact.CornerRadical
namespace Q473Plus.Exact
open NormedSpace
variable {p : ℕ} [Fact p.Prime] {A : Type} [NormedRing A]
    [NormedAlgebra ℚ_[p] A]
noncomputable local instance scalarModule : Module ℤ_[p] A :=
  Module.compHom A (algebraMap ℤ_[p] ℚ_[p])

noncomputable def operatorBracket (p : ℕ) [Fact p.Prime] (A : Type) [NormedRing A]
    [NormedAlgebra ℚ_[p] A] : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A :=
  LinearMap.mk₂ ℤ_[p] (fun x y : A => x*y-y*x)
    (by intros; rw [add_mul,mul_add];abel)
    (by
      intro c x y
      change ((algebraMap ℤ_[p] ℚ_[p] c) • x)*y-y*((algebraMap ℤ_[p] ℚ_[p] c) • x) =
        (algebraMap ℤ_[p] ℚ_[p] c) • (x*y-y*x)
      rw [smul_mul_assoc,mul_smul_comm,smul_sub])
    (by intros;rw [add_mul,mul_add];abel)
    (by
      intro c x y
      change x*((algebraMap ℤ_[p] ℚ_[p] c) • y)-((algebraMap ℤ_[p] ℚ_[p] c) • y)*x =
        (algebraMap ℤ_[p] ℚ_[p] c) • (x*y-y*x)
      rw [smul_mul_assoc,mul_smul_comm,smul_sub])

end Q473Plus.Exact
