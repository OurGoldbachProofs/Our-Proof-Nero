import Mathlib
namespace Q473Plus.Lie.Greenberg
variable {p : ℕ} [Fact p.Prime]

theorem padic_henselian : HenselianLocalRing ℤ_[p] where
  is_henselian f hf x h₁ h₂ :=
    HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal ℤ_[p]) f hf x h₁
      (h₂.map (Ideal.Quotient.mk _))

theorem padic_cut_conditions (n : ℕ) (hn : 0 < n) :
    (p : ℤ_[p])^n ≠ 0 ∧ ¬ IsUnit ((p : ℤ_[p])^n) ∧
    ∀ m : ℕ, 0 < m → ¬ ((p : ℤ_[p])^n)^(m+1) ∣ (m : ℤ_[p]) := by
  refine ⟨pow_ne_zero n (NeZero.ne _),?_,?_⟩
  · intro hu
    exact PadicInt.prime_p.not_isUnit (isUnit_of_dvd_unit
      (dvd_pow_self _ hn.ne') hu)
  intro m hm h
  have ne : (m : ℤ_[p]) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← pow_mul] at h
  have le := (PadicInt.mem_span_pow_iff_le_valuation _ ne (n*(m+1))).mp
    (Ideal.mem_span_singleton.mpr h)
  have val : (m : ℤ_[p]).valuation = multiplicity p m := by
    simp [PadicInt.valuation,Padic.valuation_natCast]
  rw [val] at le
  have h₁ : multiplicity p m ≤ Nat.log p m := multiplicity_le_nat_log m
  have h₂ := Nat.log_lt_self p hm.ne'
  have h₃ := Nat.le_mul_of_pos_left (m+1) hn
  omega
end Q473Plus.Lie.Greenberg
