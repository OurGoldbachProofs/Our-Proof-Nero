import Q473Plus.Lie.PowerDifference
import Q473Plus.Exact.PadicWords
namespace Q473Plus.Lie
open Nat
variable {p : ℕ} [Fact p.Prime] {A : Type*} [Ring A] [Algebra ℤ_[p] A]

theorem factorial_difference (n : ℕ) (x y : A) (hx : ∃ a : A, x = (p : ℤ_[p]) • a)
    (hy : ∃ b : A, y = (p : ℤ_[p]) • b) (h : ∃ z : A, x-y = (p : ℤ_[p])^n • z)
    (i : ℕ) : ∃ z : A, x^i-y^i = (i.factorial : ℤ_[p]) • ((p : ℤ_[p])^n • z) := by
  cases i with
  | zero => exact ⟨0,by simp⟩
  | succ j =>
    obtain ⟨u,hu⟩ := Q473Plus.Exact.padicFactor (p := p) _ (factorial_pos (j+1))
    obtain ⟨z,hz⟩ := power_difference (p : ℤ_[p]) n x y hx hy h j
    have lt := multiplicity_factorial_lt_of_ne_zero p (Nat.succ_ne_zero j)
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ lt)
    refine ⟨(↑(u⁻¹) : ℤ_[p]) • ((p : ℤ_[p])^m • z),?_⟩
    rw [hz,hu]
    simp only [smul_smul]
    congr 1
    nth_rw 1 [hm]
    rw [pow_add,pow_add]
    calc
      _ = (p : ℤ_[p]) ^ multiplicity p (j+1).factorial *
          (p : ℤ_[p]) ^ n * (p : ℤ_[p]) ^ m * ((u : ℤ_[p]) * (↑(u⁻¹) : ℤ_[p])) := by
        rw [Units.mul_inv,mul_one]
        ring
      _ = _ := by ring

end Q473Plus.Lie
