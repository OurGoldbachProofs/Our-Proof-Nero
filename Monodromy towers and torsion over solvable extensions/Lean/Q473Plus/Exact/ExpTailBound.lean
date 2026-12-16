import Q473Plus.Exact.PadicWords
namespace Q473Plus.Exact
open NormedSpace Filter Topology
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A]

theorem exp_tail_bound (a : A) (ha : ‖a‖ ≤ 1) (j : ℕ) :
    ‖((j+2).factorial : ℚ_[p])⁻¹ • (((p : ℚ_[p])^2 • a)^(j+1))‖ ≤ ‖a‖ := by
  obtain ⟨u,hu⟩ := padicFactor (p := p) _ (Nat.factorial_pos (j+2))
  have lt : multiplicity p (j+2).factorial < j+2 :=
    multiplicity_factorial_lt_of_ne_zero p (Nat.succ_ne_zero (j+1))
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le
    (show multiplicity p (j+2).factorial ≤ 2*(j+1) by omega)
  let c := ((p : ℤ_[p])^m * (↑(u⁻¹) : ℤ_[p]))
  have eq : ((j+2).factorial : ℚ_[p]) * (c : ℚ_[p]) = (p : ℚ_[p])^(2*(j+1)) := by
    have e : ((j+2).factorial : ℤ_[p]) * c = (p : ℤ_[p])^(2*(j+1)) := by
      unfold c
      rw [hu,hm,pow_add,mul_mul_mul_comm,Units.mul_inv,mul_one]
    simpa using congrArg (algebraMap ℤ_[p] ℚ_[p]) e
  have ne : ((j+2).factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [smul_pow,← pow_mul,← eq,mul_smul,inv_smul_smul₀ ne,norm_smul]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) c.property)
  clear eq c hm ne hu lt
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ha).trans (by
      exact ih))
end Q473Plus.Exact
