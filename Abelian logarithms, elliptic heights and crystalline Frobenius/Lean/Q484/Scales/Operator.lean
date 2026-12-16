import Q484.Scales.Euclidean
import Q484.Stopping.ActualSampling

namespace Q484.Scales
open Q484.Stopping
open scoped Classical

theorem polynomial_overhead {m : ℕ} (hm : 0 < m) (k d : ℕ) :
    ((m:ℝ)^(k*d)) * ((m:ℝ)^(k*d)) * Real.exp (((k:ℝ)+6)*m*Real.log m) ≤
      Real.exp (((k:ℝ) + 6 + 2*k*d)*m*Real.log m) := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have hl := Real.log_nonneg h1
  have hp : (m:ℝ)^(k*d) = Real.exp (((k*d:ℕ):ℝ)*Real.log m) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [hp, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Nat.cast_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ (k:ℝ)*d*Real.log m by positivity)]

theorem sampled_operator {κ : Type} [Fintype κ] [DecidableEq κ]
    {h : κ → ℂ} {m k N : ℕ} [NeZero N]
    {S : AddSubgroup (κ → ZMod N)} [Fintype S]
    (hm : 0 < m) (hN : N = m ^ k) (hi : S.index = m) (hs : sampledBounds h m k N S) :
    let A := sampleJets (latticePair S) (latticeNode h) m
    let H := Real.exp (((k:ℝ)+6+2*k*Fintype.card κ)*m*Real.log m)
    ∃ T : Matrix (Multiplicative (κ → ZMod N)) (Multiplicative S × Fin m) ℂ,
      T * A = 1 ∧ A * T = 1 ∧
      ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ H ∧
      ‖(Matrix.toEuclideanLin T).toContinuousLinearMap‖ ≤ H := by
  intro A H
  obtain ⟨T, hT, hT', ha, hb⟩ := hs
  have hcol : Fintype.card (Multiplicative (κ → ZMod N)) = m^(k * Fintype.card κ) := by
    rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative (κ → ZMod N) ≃ _),
      Fintype.card_fun, ZMod.card, hN, pow_mul]
  have hrow : Fintype.card (Multiplicative S × Fin m) = m^(k * Fintype.card κ) := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm, ← index_card_multiplicative S m hi, hcol]
  refine ⟨T, hT, hT', (euclidean_opNorm_le A (Real.exp_pos _).le ha).trans ?_,
    (euclidean_opNorm_le T (Real.exp_pos _).le hb).trans ?_⟩
  all_goals
    rw [hrow, hcol, Nat.cast_pow]
    exact polynomial_overhead hm k (Fintype.card κ)

end Q484.Scales
