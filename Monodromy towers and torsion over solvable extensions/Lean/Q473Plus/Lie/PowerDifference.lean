import Mathlib
namespace Q473Plus.Lie

theorem power_difference {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (p : R) (n : ℕ) (x y : A) (hx : ∃ a : A, x = p • a)
    (hy : ∃ b : A, y = p • b) (h : ∃ z : A, x-y = p^n • z) (j : ℕ) :
    ∃ z : A, x^(j+1)-y^(j+1) = p^(n+j) • z := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨z,hz⟩ := h
  induction j with
  | zero => simpa using (show ∃ z : A, p • a - p • b = p^n • z from ⟨z,hz⟩)
  | succ j ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u*a + b^(j+1)*z,?_⟩
    calc
      _ = ((p • a)^(j+1)-(p • b)^(j+1))*(p • a) +
          (p • b)^(j+1)*(p • a-p • b) := by
            rw [pow_succ (p • a) (j+1),pow_succ (p • b) (j+1)]
            rw [sub_mul,mul_sub]
            abel
      _ = _ := by
        rw [hu,hz,smul_pow,smul_mul_assoc,mul_smul_comm,smul_smul,
          smul_mul_assoc,mul_smul_comm,smul_smul,← pow_succ,
          mul_comm (p^(j+1)) (p^n),← pow_add,smul_add,Nat.add_assoc]

end Q473Plus.Lie
