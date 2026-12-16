import Q484.MovingCompare.CostRound

namespace Q484.MovingCompare
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem slack_total {U S K W P : ℝ}
    (hu : 1024 ≤ U) (hs : S ≤ U) (hs0 : 0 ≤ S) (hw : 0 ≤ W) (hp : 0 ≤ P)
    (hk : K ≤ (W+P+1)*U^2) :
    U+1 + P/3 + (W+2)*U^100 + U^380 + 2 +
      (3*U + (U+1) + (U+K+1)*(S+1) + (2*U+K+2)) ≤ U^400*(W+P+1) := by
  let V := W+P+1
  have hv : 1 ≤ V := by unfold V; linarith
  have hv0 : 0 ≤ V := zero_le_one.trans hv
  have h1 : 1 ≤ U := by linarith
  have h0 : 0 ≤ U := zero_le_one.trans h1
  have hmono (n : ℕ) (hn : n ≤ 380) : V*U^n ≤ V*U^380 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hn) hv0
  have hpow (n : ℕ) : U^n ≤ V*U^n := le_mul_of_one_le_left (by positivity) hv
  have h2 : U ≤ V*U^2 := (show U ≤ U^2 by nlinarith only [h1]).trans (hpow 2)
  have hV : V ≤ V*U^380 := le_mul_of_one_le_right hv0 (one_le_pow₀ h1)
  have hpV : P ≤ V := by unfold V; linarith
  have hwV : W+2 ≤ 2*V := by unfold V; linarith
  change K ≤ V*U^2 at hk
  have hprod : (U+K+1)*(S+1) ≤ 6*(V*U^380) := by
    have hl : U+K+1 ≤ 3*(V*U^2) := by linarith only [hk,h2,h1]
    have hr : S+1 ≤ 2*U := by linarith only [hs,h1]
    refine (mul_le_mul hl hr (by positivity) (by positivity)).trans ?_
    linarith only [hmono 3 (by decide)]
  have htop : 1024*(V*U^380) ≤ U^400*V := by
    have h := mul_le_mul_of_nonneg_right hu (pow_nonneg h0 380)
    rw [← pow_succ'] at h
    have hh := mul_le_mul_of_nonneg_right
      (h.trans (pow_le_pow_right₀ h1 (by decide : 381 ≤ 400))) hv0
    linarith only [hh]
  change _ ≤ U^400*V
  linarith only [hprod,htop,hpow 380,hV,hpV,hv,hmono 2 (by decide),h2,hk,
    mul_le_mul_of_nonneg_right hwV (pow_nonneg h0 100),hmono 100 (by decide)]

private theorem slack_tail {U : ℝ} {s t b : ℕ} (hu : 1024 ≤ U)
    (hs : (s : ℝ) ≤ U) (ht : (t : ℝ) = U^100) (hb : U^400 ≤ (b : ℝ)) :
    U*t + (U+1) + (U+2) + (4*U+6)*((s+2 : ℕ) : ℝ)*t + U^380 + 1 ≤ b := by
  have h1 : 1 ≤ U := by linarith
  have h0 : 0 ≤ U := zero_le_one.trans h1
  have h2 : 4*U+6 ≤ U^2 := by nlinarith only [hu]
  have h200 := h2.trans (pow_le_pow_right₀ h1 (by decide : 2 ≤ 200))
  have hB : 2*U^380 ≤ (b : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (show 2 ≤ U by linarith) (pow_nonneg h0 380)
    rw [← pow_succ'] at h
    exact (h.trans (pow_le_pow_right₀ h1 (by decide : 381 ≤ 400))).trans hb
  have hE : U*t ≤ U^200 := by
    rw [ht, ← pow_succ']
    exact pow_le_pow_right₀ h1 (by decide)
  have hS : ((s+2 : ℕ) : ℝ) ≤ U^2 := by push_cast; linarith
  exact round_tail_budget (by linarith : 8 ≤ U) hS ht.le hE
    (by linarith : U+1 ≤ U^200) (by linarith : U+2 ≤ U^200) h200 hB

theorem round_slack {u s k t : ℕ} {W precision : ℝ}
    (hu : 1024 ≤ u) (hs : s ≤ u) (ht : (t : ℝ) = (u : ℝ)^100)
    (hw : 0 ≤ W) (hp0 : 0 ≤ precision)
    (hslack : (u : ℝ)^400*(W+precision+1) ≤ (2 : ℝ)^u)
    (hk : (k : ℝ) ≤ (W+precision+1)*(u : ℝ)^2) :
    ∃ prec : ℝ,
      ((u : ℝ)+1) + precision / 3 + (W+2)*t + (u : ℝ)^380 + 2 ≤ prec ∧
      ((u : ℝ)+1) + (W+1)*t + (u : ℝ)^380 + 2 ≤ ((2^u : ℕ) : ℝ) ∧
      (u : ℝ)*t + ((u : ℝ)+1) + ((u : ℝ)+2) +
        (4*(u : ℝ)+6)*((s+2 : ℕ) : ℝ)*t + (u : ℝ)^380 + 1 ≤ ((u^400 : ℕ) : ℝ) ∧
      prec + ((3*u + (u+1) + (u+k+1)*(s+1) + (2*u+k+2) : ℕ) : ℝ) ≤ ((2^u : ℕ) : ℝ) ∧
      k+1 ≤ 2^u ∧ 0 ≤ prec := by
  have hu' : 1024 ≤ (u : ℝ) := by exact_mod_cast hu
  have hs' : (s : ℝ) ≤ u := by exact_mod_cast hs
  let prec := ((u : ℝ)+1) + precision / 3 + (W+2)*t + (u : ℝ)^380 + 2
  have hp : 0 ≤ prec := by unfold prec; positivity
  have hr : prec + ((3*u + (u+1) + (u+k+1)*(s+1) + (2*u+k+2) : ℕ) : ℝ) ≤
      ((2^u : ℕ) : ℝ) := by
    unfold prec
    rw [ht]
    push_cast
    exact (slack_total hu' hs' (Nat.cast_nonneg s) hw hp0 hk).trans hslack
  refine ⟨prec,le_rfl,?_,?_,hr,?_,hp⟩
  · refine le_trans ?_ ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hr)
    unfold prec
    linarith only [hp0, Nat.cast_nonneg (α := ℝ) t]
  · exact slack_tail hu' hs' ht (by rw [Nat.cast_pow])
  · have h : 3*u + (u+1) + (u+k+1)*(s+1) + (2*u+k+2) ≤ 2^u := by
      exact_mod_cast ((le_add_of_nonneg_left hp).trans hr)
    omega

end Q484.MovingCompare
