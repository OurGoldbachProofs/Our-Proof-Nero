import Q473Plus.Exact.PadicWords
namespace Q473Plus
open NormedSpace
variable {p : ℕ} [Fact p.Prime] {A : Type*} [Ring A] [Algebra ℤ_[p] A]

theorem shifted_factorial_term (x : A) (hx : ∃ a : A, x = (p : ℤ_[p])^2 • a)
    (j : ℕ) : ∃ z : A, x^(j+2) = ((j+2).factorial : ℤ_[p]) • (x * (p • z)) := by
  obtain ⟨u,hu⟩ := Exact.padicFactor (p := p) _ (Nat.factorial_pos (j+2))
  have lt : multiplicity p (j+2).factorial < j+2 := multiplicity_factorial_lt_of_ne_zero p (Nat.succ_ne_zero (j+1))
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le
    (show multiplicity p (j+2).factorial + 1 ≤ 2*(j+1) by omega)
  obtain ⟨a,ha⟩ := hx
  refine ⟨(↑(u⁻¹) : ℤ_[p]) • ((p : ℤ_[p])^m • a^(j+1)),?_⟩
  rw [pow_succ',← Nat.cast_smul_eq_nsmul ℤ_[p] p,hu,← mul_smul_comm]
  congr 1
  rw [ha,smul_pow,← pow_mul,hm,pow_add,pow_succ]
  simp only [smul_smul]
  congr 1
  calc
    _ = (p : ℤ_[p]) ^ multiplicity p (j+2).factorial * p *
        (p : ℤ_[p]) ^ m * ((u : ℤ_[p]) * (↑(u⁻¹) : ℤ_[p])) := by rw [Units.mul_inv,mul_one]
    _ = _ := by ring

end Q473Plus


