import Q484.Compression.AssembleGlobal

namespace Q484.Compression
open Q484.Compression Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem globalConditionFactors {m b c d : ℕ} {L ε r : ℝ}
    (hL : 1 ≤ L) (he : 0 < ε) (hb : L ≤ 2^b) (hc : ε⁻¹ ≤ 2^c)
    (hm : m ≤ 2^d) (hr : 0 ≤ r) (hd : r ≤ 2^d) :
    r * (1 * (((L+1)^(m-1) * (ε^(m-1))⁻¹) * (m.factorial : ℝ))) ≤
      2^(d+(b+1+c+d)*m) ∧ r * (L^m * 1) ≤ 2^(d+(b+1+c+d)*m) := by
  have h1 : L + 1 ≤ 2^(b+1) := by rw [pow_succ]; linarith
  have hl : 0 ≤ L := by linarith
  have hf : (m.factorial : ℝ) ≤ ((2:ℝ)^d)^m := by
    exact_mod_cast (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left hm m)
  have hpow : (L+1)^(m-1) ≤ ((2:ℝ)^(b+1))^m :=
    (pow_le_pow_left₀ (by positivity) h1 _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.sub_le _ _))
  have hinv : (ε^(m-1))⁻¹ ≤ ((2:ℝ)^c)^m := by
    rw [← inv_pow]
    exact (pow_le_pow_left₀ (by positivity) hc _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.sub_le _ _))
  rw [pow_add (2:ℝ) d, pow_mul (2:ℝ) (b+1+c+d)]
  constructor
  · rw [pow_add (2:ℝ) (b+1+c) d, pow_add (2:ℝ) (b+1) c, mul_pow, mul_pow, one_mul]
    gcongr
  · rw [mul_one]
    exact mul_le_mul hd (pow_le_pow_left₀ hl (hb.trans
      (pow_le_pow_right₀ (by norm_num) (by omega))) _) (by positivity) (by positivity)

theorem GlobalInputs.bound_le {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : GlobalInputs Ξ X D κ W k m J d₀ N full q)
    {b c d p : ℕ} {budget : ℝ} (hb : u.L₀ ≤ 2^b) (hc : u.ε⁻¹ ≤ 2^c)
    (hm : m ≤ 2^d) (ha : u.a₁ ≤ 2^p) (ha' : u.b₁ ≤ 2^p)
    (hsize : ((d+full.card*(d+(b+1+c+d)*m)+p : ℕ) : ℝ) ≤ budget) :
    letI := u.finH
    Fintype.card (AddChar u.H ℂ × Fin m) ≤ 2^d →
    Fintype.card ((↥full → u.H × Fin m) × (JetIndex (fullᶜ).card J ×
      ((↥full → D) × (W × (Fin k → Fin N))))) ≤ 2^d →
    u.bound ≤ (2:ℝ)^budget := by
  letI := u.finH
  intro hr hn
  have h := globalConditionFactors u.hL u.hε hb hc hm
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (AddChar u.H ℂ × Fin m))) (by exact_mod_cast hr)
  have hn' : (Fintype.card ((↥full → u.H × Fin m) × (JetIndex (fullᶜ).card J ×
      ((↥full → D) × (W × (Fin k → Fin N))))) : ℝ) ≤ 2^d := by exact_mod_cast hn
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hsize)
  rw [Real.rpow_natCast, pow_add _ (d+_) p, pow_add _ d,
    Nat.mul_comm full.card, pow_mul _ (d+_), mul_assoc]
  unfold GlobalInputs.bound
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hL := u.hL
  have hl : 0 ≤ u.L₀ := by linarith
  have he := u.hε
  apply max_le
  · refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ha' (by positivity)) (by positivity)) ?_
    exact mul_le_mul hn' (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by positivity) h.1 _) (by positivity)) (by positivity) (by positivity)
  · rw [mul_comm u.a₁]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)) ?_
    exact mul_le_mul hn' (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by positivity) h.2 _) (by positivity)) (by positivity) (by positivity)

end Q484.Compression

