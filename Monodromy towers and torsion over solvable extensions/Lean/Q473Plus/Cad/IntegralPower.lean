import Mathlib
namespace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {A : Type*} [Ring A] [Algebra ℤ_[p] A]

theorem integral_power {i : ℕ} (hi : 0 < i) (g : A)
    (hg : ∃ x, g - 1 = (p : ℤ_[p])^i • x) :
    ∃ y, g^p - 1 = (p : ℤ_[p])^(i+1) • y := by
  obtain ⟨x,hx⟩ := hg
  have lin (m : ℕ) : ∃ a, g^m - 1 = (p : ℤ_[p])^i • (m • x) +
      (p : ℤ_[p])^(i+i) • a := by
    induction m with
    | zero => exact ⟨0,by simp⟩
    | succ m ih =>
      obtain ⟨a,ha⟩ := ih
      refine ⟨a*g + (m • x)*x,?_⟩
      calc
        _ = (g^m - 1)*g + (g-1) := by rw [pow_succ,sub_mul,one_mul]; abel
        _ = _ := by
          rw [ha,hx,add_mul,smul_mul_assoc,smul_mul_assoc ((p : ℤ_[p])^(i+i)) a g,succ_nsmul,smul_add,smul_add]
          have h : (m • x)*g = m • x + (p : ℤ_[p])^i • ((m • x)*x) := by
            rw [← mul_smul_comm,← hx,mul_sub,mul_one]; abel
          rw [h,smul_add,smul_smul,← pow_add]; abel
  obtain ⟨a,ha⟩ := lin p
  obtain ⟨b,hb⟩ := pow_dvd_pow (p : ℤ_[p]) (show i+1 ≤ i+i by omega)
  exact ⟨x + b • a,by rw [ha,← Nat.cast_smul_eq_nsmul ℤ_[p] p x,smul_smul,← pow_succ,hb,
    mul_smul,smul_add]⟩
end Q473Plus.Cad
