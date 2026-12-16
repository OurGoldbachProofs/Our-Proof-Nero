import Q484.Compression.PhysicalPacking

namespace Q484.TraceFull
open Q484.Criterion Q484.Tensor Q484.Spectral Real Filter
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

private theorem packing_slack {u : ℝ} (hu : 2 ≤ u) :
    1 / u^201 ≤ logb 2 (1 + 1 / u^200) := by
  have hu₀ : 0 < u := by linarith
  have ht : 1 / u^200 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by linarith))
  have h := log_le_sub_one_of_pos (show 0 < (1 + 1 / u^200)⁻¹ by positivity)
  rw [log_inv] at h
  rw [logb, le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  calc
    _ ≤ 1 / u^201 := mul_le_of_le_one_right (by positivity)
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
    _ ≤ (1 / u^200) / (1 + 1 / u^200) := by
      rw [show 201 = 200 + 1 by decide, pow_succ, ← div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = 1 - (1 + 1 / u^200)⁻¹ := by
      have hx : 0 < 1 + 1 / u^200 := by positivity
      generalize 1 / u^200 = x at hx ⊢
      field_simp
      ring
    _ ≤ _ := by linarith

/-- A finite instance of the three uniform asymptotic hypotheses.
Only exponents 201 and 500 and a fixed logarithmic gap are used. -/
theorem node_dimensions {I H : Type} [Fintype I] [Fintype H]
    {A s d U ρ : ℕ} (ha : 0 < A) (hi : 0 < Fintype.card I)
    (hh : 0 < Fintype.card H) (hd : 0 < d) (hu : 2 ≤ U)
    (hs : (s:ℝ) + logb 2 d ≤ (U:ℝ)/2)
    (size : logb 2 ((A:ℝ)*Fintype.card I*Fintype.card H) ≤
      (s:ℝ) + logb 2 d + 1/(U:ℝ)^201)
    (gap : 7 + 600 * logb 2 U ≤ (s:ℝ) - logb 2 A - 2 * logb 2 (Fintype.card H))
    (rank : (ρ:ℝ) / ((A:ℝ)*Fintype.card I*Fintype.card H) ≤ ((U:ℝ)^500)⁻¹) :
    ∃ (r : ℕ) (c h : ℝ), 0 < r ∧ 0 ≤ c ∧ 0 ≤ h ∧ c ≤ (U:ℝ) ∧
      c + h ≤ (s:ℝ) + log d / log 2 + ((U:ℝ)^100)⁻¹ ∧ 1 ≤ (s:ℝ) - 2*h ∧
      (Fintype.card (Fin r × I) : ℝ) ≤ exp (c * log 2) ∧
      (Fintype.card (Fin (packingBound A r s) × H) : ℝ) ≤ exp (h * log 2) ∧
      (ρ:ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
        Fintype.card (Fin (packingBound A r s) × H) * ((U:ℝ)^500)⁻¹ := by
  have hu' : (2:ℝ) ≤ U := by exact_mod_cast hu
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt hd
  have hh' : (1:ℝ) ≤ Fintype.card H := by exact_mod_cast Nat.succ_le_of_lt hh
  have hstep : s+1 ≤ U := by
    have hp : 0 ≤ logb 2 d := div_nonneg (log_nonneg hd') hl.le
    exact_mod_cast (show (s:ℝ) + 1 ≤ U by linarith)
  have gain : 7 * log 2 + 600 * log U ≤
      (s:ℝ)*log 2 - log A - 2*log (Fintype.card H) := by
    unfold logb at gap
    have h := mul_le_mul_of_nonneg_right gap hl.le
    simpa only [add_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ hl.ne'] using h
  have bound : log ((A:ℝ)*Fintype.card I*Fintype.card H) ≤
      ((s:ℝ) + logb 2 d + 1/(U:ℝ)^201) * log 2 := (div_le_iff₀ hl).mp size
  have vol : (A:ℝ)*Fintype.card I*Fintype.card H ≤
      2^s*d*(1+1/(U:ℝ)^200) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    conv_rhs =>
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_pow]
    have slack := (le_div_iff₀ hl).mp (packing_slack hu')
    unfold logb at bound
    rw [add_mul, add_mul, div_mul_cancel₀ _ hl.ne'] at bound
    linarith
  have cap : A * Fintype.card I ≤ 2^U := by
    have hsmall : 1/(U:ℝ)^201 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by linarith))
    have hfull : (A:ℝ)*Fintype.card I*Fintype.card H ≤ (2:ℝ)^U := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow]
      exact bound.trans (mul_le_mul_of_nonneg_right (by linarith) hl.le)
    exact_mod_cast (le_mul_of_one_le_right (show 0 ≤ (A:ℝ)*Fintype.card I by positivity) hh').trans hfull
  obtain ⟨hc,hh₀,hcu,_,hv,hg,hr,_,hc',hh',_⟩ :=
    physical_packing (Fin A) I H s d U (by simpa using ha) hi hh hd hu hstep
      (by simpa using cap) (by simpa using vol) (by simpa using gain)
  simp only [Fintype.card_fin] at hc hh₀ hcu hv hg hr hc' hh'
  refine ⟨_,_,_,hr,hc,hh₀,hcu,hv,hg,hc',hh',packedRank I H hr (Nat.cast_nonneg U) ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp rank

open Asymptotics

/-- The index after which the estimates hold is independent of the node,
the two state spaces and the actual correction width. -/
theorem uniform_node_dimensions {U : ℕ → ℕ} {δ ε g : ℕ → ℝ}
    (hu : Tendsto U atTop atTop)
    (hδ : δ =o[atTop] (fun i => 1 / (U i : ℝ)^201))
    (hε : ε =o[atTop] (fun i => ((U i : ℝ)^500)⁻¹))
    (hg : Tendsto g atTop atTop) :
    ∀ᶠ i in atTop, ∀ {I H : Type} [Fintype I] [Fintype H] {A s d ρ : ℕ},
      0 < A → 0 < Fintype.card I → 0 < Fintype.card H → 0 < d →
      (s:ℝ) + logb 2 d ≤ (U i:ℝ)/2 →
      logb 2 ((A:ℝ)*Fintype.card I*Fintype.card H) ≤ (s:ℝ) + logb 2 d + δ i →
      g i ≤ ((s:ℝ) - logb 2 A - 2 * logb 2 (Fintype.card H)) / logb 2 (U i) →
      (ρ:ℝ) / ((A:ℝ)*Fintype.card I*Fintype.card H) ≤ ε i →
      ∃ (r : ℕ) (c h : ℝ), 0 < r ∧ 0 ≤ c ∧ 0 ≤ h ∧ c ≤ (U i:ℝ) ∧
        c + h ≤ (s:ℝ) + log d / log 2 + ((U i:ℝ)^100)⁻¹ ∧ 1 ≤ (s:ℝ) - 2*h ∧
        (Fintype.card (Fin r × I) : ℝ) ≤ exp (c * log 2) ∧
        (Fintype.card (Fin (packingBound A r s) × H) : ℝ) ≤ exp (h * log 2) ∧
        (ρ:ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
          Fintype.card (Fin (packingBound A r s) × H) * ((U i:ℝ)^500)⁻¹ := by
  filter_upwards [hu.eventually (eventually_ge_atTop 2), hg.eventually (eventually_ge_atTop 607),
    hδ.def zero_lt_one, hε.def zero_lt_one] with i hu' hg' hd' he'
  intro I H _ _ A s d ρ ha hi hh hd hs size gap rank
  simp only [one_mul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1 / (U i:ℝ)^201 by positivity),
    abs_of_nonneg (show 0 ≤ ((U i:ℝ)^500)⁻¹ by positivity)] at hd' he'
  have hl : 1 ≤ logb 2 (U i) := by
    rw [logb, le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)), one_mul]
    exact log_le_log (by norm_num) (by exact_mod_cast hu')
  have hgap := (le_div_iff₀ (zero_lt_one.trans_le hl)).mp (hg'.trans gap)
  exact node_dimensions (I := I) (H := H) (A := A) (s := s) (d := d) (ρ := ρ) ha hi hh hd hu' hs
    (size.trans (add_le_add le_rfl ((le_abs_self _).trans hd')))
    (by linarith only [hl, hgap])
    (rank.trans ((le_abs_self _).trans he'))

end Q484.TraceFull
