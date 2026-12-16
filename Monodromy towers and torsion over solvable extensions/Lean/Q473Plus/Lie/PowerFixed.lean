import Mathlib
namespace Q473Plus.Lie
open Matrix
variable {p d : ℕ} [Fact p.Prime]
abbrev Mat (d p : ℕ) [Fact p.Prime] := Matrix (Fin d) (Fin d) ℤ_[p]

theorem power_fixed (g : Mat d p) (small : ∃ X, g - 1 = (p : ℤ_[p]) • X)
    (v : Fin d → ℤ_[p]) (k : ℕ) (fixed : ∃ w, g *ᵥ v - v = (p : ℤ_[p])^k • w)
    (n : ℕ) : ∃ w, (g^(p^n) - 1) *ᵥ v = (p : ℤ_[p])^(n+k) • w := by
  obtain ⟨X,hX⟩ := small
  have multiple (a : ℕ) : ∃ Y, g^a - 1 = (p : ℤ_[p]) • Y := by
    refine ⟨(∑ i ∈ Finset.range a, g^i) * X, ?_⟩
    rw [← geom_sum_mul g a,hX,mul_smul_comm]
  induction n with
  | zero => simpa [sub_mulVec] using fixed
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    choose Y hY using fun i : ℕ => multiple (p^n*i)
    have e : (∑ i ∈ Finset.range p, (g^(p^n))^i) =
        (p : ℤ_[p]) • (1 + ∑ i ∈ Finset.range p, Y i) := by
      have h (i : ℕ) : (g^(p^n))^i = 1 + (p : ℤ_[p]) • Y i := by
        rw [← pow_mul,← hY]; abel
      simp only [h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
        ← Finset.smul_sum,smul_add,Nat.cast_smul_eq_nsmul]
    refine ⟨(1 + ∑ i ∈ Finset.range p, Y i) *ᵥ w, ?_⟩
    rw [pow_succ, pow_mul, ← geom_sum_mul (g^(p^n)) p, ← mulVec_mulVec, hw, e,
      smul_mulVec,mulVec_smul,smul_smul,show n+1+k = 1+(n+k) by omega,
      pow_add (p : ℤ_[p]) 1 (n+k),pow_one]

end Q473Plus.Lie
