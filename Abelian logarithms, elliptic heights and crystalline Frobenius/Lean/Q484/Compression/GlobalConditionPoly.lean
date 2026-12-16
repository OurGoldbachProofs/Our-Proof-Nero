import Q484.Compression.GlobalCondition
import Q484.Compression.ConditionBudget

namespace Q484.Compression
open Q484.Compression Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem GlobalInputs.bound_le_poly {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : GlobalInputs Ξ X D κ W k m J d₀ N full q)
    {P : ℕ} {E : ℝ} (hP : 4 ≤ P) (hm : m ≤ P^2) (hf : full.card ≤ P) (hE : 10 ≤ E)
    (hb : u.L₀ ≤ 2^(P^4)) (he : (2:ℝ)^(-(P:ℝ)^4)/3 ≤ u.ε)
    (ha : u.a₁ ≤ 2^(P^4)) (ha' : u.b₁ ≤ 2^(P^4)) :
    letI := u.finH
    Fintype.card (AddChar u.H ℂ × Fin m) ≤ 2^(P^4) →
    Fintype.card ((↥full → u.H × Fin m) × (JetIndex (fullᶜ).card J ×
      ((↥full → D) × (W × (Fin k → Fin N))))) ≤ 2^(P^4) →
    u.bound ≤ (2:ℝ)^((P:ℝ)^E) := by
  have hc : u.ε⁻¹ ≤ 2^(P^4+2) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Nat.cast_pow, Real.rpow_natCast] at he
    rw [← one_div]
    refine (one_div_le_one_div_of_le (by positivity) he).trans ?_
    rw [one_div, inv_div, div_inv_eq_mul, pow_add, mul_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have hd : m ≤ 2^(P^4) :=
    (hm.trans (Nat.pow_le_pow_right (by omega : 1 ≤ P) (by decide : 2 ≤ 4))).trans
      (show P^4 < 2^(P^4) from Nat.lt_two_pow_self).le
  exact u.bound_le hb hc hd ha ha' (condition_budget hP hm hf hE)

end Q484.Compression

