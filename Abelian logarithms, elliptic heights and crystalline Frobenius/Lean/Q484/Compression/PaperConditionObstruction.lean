import Q484.Compression.ConditionObstruction

namespace Q484.Compression
open Q484.Scales Q484.Smooth Q484.Tensor Q484.Readout Filter
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

theorem paper_condition_obstruction {m D : ℕ → ℕ} (h : PaperScale m D)
    {a : ℝ} (ha : 0 < a) (E : ℝ)
    {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X F κ W : Type} {k r J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype F] [DecidableEq F]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] :
    ∀ᶠ i in atTop, ∀ u : GlobalInputs Ξ X F κ W k r J d₀ N full q,
      2 ≤ r → 0 < full.card → 1 ≤ u.b₁ →
      (letI := u.finH
       0 < Fintype.card ((↥full → u.H × Fin r) ×
         (JetIndex (fullᶜ).card J × ((↥full → F) × (W × (Fin k → Fin N)))))) →
      u.ε ≤ (2:ℝ)^(-(m i:ℝ)^4)/3 →
      (2:ℝ)^((m i:ℝ)*smoothR (m i)^E) < u.bound := by
  filter_upwards [small_condition_obstruction h ha E, h.precision_square a 0,
    h.m_top.eventually (eventually_ge_atTop 2)] with i ho hp hm
  intro u hr hf hb hc he
  apply ho u.ε u.bound u.hε _ (fun hε => u.inv_le_bound hr hf hε hb hc)
  simp only [Real.rpow_zero, mul_one] at hp
  have hm' : (2:ℝ) ≤ m i := by exact_mod_cast hm
  have hs : (2:ℝ) ≤ (m i:ℝ)^2 := by nlinarith
  refine he.trans ((div_le_self (by positivity) (by norm_num)).trans ?_)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (m i:ℝ))]

end Q484.Compression
