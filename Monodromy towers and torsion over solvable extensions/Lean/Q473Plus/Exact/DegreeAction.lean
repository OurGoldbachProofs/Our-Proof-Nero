import Q473Plus.Exact.BracketAction
namespace Q473Plus.Exact
open Module
variable {K A : Type} [Field K] [Ring A] [Algebra K A]

def DegreeAction (n : ℕ) (x : A) (T : Module.End K (A × K)) : Prop :=
  ∀ v, T v = (x*v.1-v.1*x + v.2 • (n • x),0)

theorem degree_letter (x : A) : DegreeAction 1 x (bracketAction K x) := by
  intro v
  rw [one_smul]
  rfl

theorem degree_add {n : ℕ} {x y : A} {T U : Module.End K (A × K)}
    (h : DegreeAction n x T) (g : DegreeAction n y U) : DegreeAction n (x+y) (T+U) := by
  intro v
  rw [LinearMap.add_apply,h,g]
  simp only [Prod.mk_add_mk,zero_add,add_mul,mul_add,smul_add]
  congr 1
  abel

theorem degree_smul {n : ℕ} {x : A} {T : Module.End K (A × K)}
    (c : K) (h : DegreeAction n x T) : DegreeAction n (c • x) (c • T) := by
  intro v
  rw [LinearMap.smul_apply,h,Prod.smul_mk,smul_zero,smul_mul_assoc,mul_smul_comm,
    smul_add,smul_sub,smul_comm n c,smul_comm v.2 c]

theorem degree_bracket {m n : ℕ} {x y : A} {T U : Module.End K (A × K)}
    (h : DegreeAction m x T) (g : DegreeAction n y U) :
    DegreeAction (m+n) (x*y-y*x) (T*U-U*T) := by
  intro v
  rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,h,g,g,h]
  simp only [Prod.mk_sub_mk,zero_smul,add_zero,sub_zero,mul_add,add_mul,mul_sub,sub_mul,
    mul_assoc,smul_mul_assoc,mul_smul_comm,add_smul,smul_sub,smul_add]
  congr 1
  abel
end Q473Plus.Exact
