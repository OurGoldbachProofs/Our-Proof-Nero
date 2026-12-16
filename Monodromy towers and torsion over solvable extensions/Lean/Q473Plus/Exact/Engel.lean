import Mathlib

namespace Q473Plus.Exact
variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]

theorem nilpotentDerivative [FiniteDimensional K A]
    (D : Module.End K A) (prod : ∀ u v, D (u*v) = D u*v + u*D v)
    (y : A) (h : D (D y) = 0) : IsNilpotent (D y) := by
  have step (u : A) (n : ℕ) :
      (D^(n+1)) (u*y) = (D^(n+1)) u * y + ((n+1 : ℕ) : K) • ((D^n) u * D y) := by
    induction n with
    | zero => simp [prod]
    | succ n ih =>
      rw [pow_succ' D (n+1),mul_apply_eq_comp,ih,map_add,map_smul,prod,prod,h,
        mul_zero,add_zero]
      rw [show D ((D^n) u) = (D^(n+1)) u by rw [pow_succ']; rfl,
        Nat.cast_succ (n+1),add_smul,one_smul]
      simp only [mul_apply_eq_comp]
      abel
  have d1 : D 1 = 0 := by
    have e := prod 1 1
    rw [one_mul,mul_one,one_mul] at e
    exact (add_left_cancel (show D 1 + D 1 = D 1 + 0 by rw [← e,add_zero]))
  have main (n : ℕ) :
      (D^n) (y^n) = (n.factorial : K) • (D y)^n ∧ (D^(n+1)) (y^n) = 0 := by
    induction n with
    | zero => simp [d1]
    | succ n ih =>
      constructor
      · rw [pow_succ y,step,ih.2,zero_mul,zero_add,ih.1,smul_mul_assoc,
          smul_smul, Nat.factorial_succ,Nat.cast_mul,pow_succ (D y)]
      · rw [pow_succ y,step,ih.2,zero_mul,smul_zero,add_zero,pow_succ' D (n+1),
          mul_apply_eq_comp,ih.2,map_zero,zero_mul]
  obtain ⟨n,_,eq⟩ := Module.End.exists_ker_pow_eq_ker_pow_succ D
  have mem : y^n ∈ LinearMap.ker (D^n) := by
    rw [eq,LinearMap.mem_ker]
    exact (main n).2
  have z := LinearMap.mem_ker.mp mem
  rw [(main n).1] at z
  exact ⟨n,(smul_eq_zero.mp z).resolve_left (by exact_mod_cast Nat.factorial_ne_zero n)⟩

end Q473Plus.Exact

