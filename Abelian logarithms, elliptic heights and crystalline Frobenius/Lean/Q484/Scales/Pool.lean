import Q484.Scales.Selection

namespace Q484.Scales
open Filter Q484.Main Q484.Stopping

noncomputable def radius (d n j : ℕ) (z : ℂ) : ℝ :=
  stageError d n j / (1 + ‖z‖)

theorem radius_spec (d n j : ℕ) (z : ℂ) : 0 < radius d n j z ∧
    radius d n j z ≤ stageError d n j ∧ radius d n j z * ‖z‖ ≤ stageError d n j := by
  have he : 0 < stageError d n j := by unfold stageError; positivity
  unfold radius
  refine ⟨by positivity, div_le_self he.le (by simp), ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem pool_data {b d : ℕ} (hb : 0 < b) (f p : ℕ) {j w : ℕ → ℕ}
    (hj : ∀ᶠ r in atTop, j r < d) (hw : ∀ᶠ r in atTop, w r ≤ d) (z : ℂ) :
    ∀ᶠ r in atTop, ∀ L : ℕ, 0 < L → L ≤ 2 ^ (window b r (j r) ^ 2) →
    let m := stageSize d (level b d r) (j r)
    let pool := conditioningPool m (L ^ w r) ∅
    (2 * L)^f < pool.card ∧
    (∀ q ∈ pool, Nat.Prime q ∧ p < q ∧ (∀ l : ℕ, l ≤ 2 * window b r (j r) → l < q) ∧
       m ≤ q * L ^ w r ∧ q * L ^ w r ≤ 2*m) ∧
    ∀ q ∈ pool, ∀ q' ∈ pool, q ≠ q' →
      2 * radius d (level b d r) (j r) z * q * q' ≤ 1 := by
  have hall := eventually_all.mpr (fun u : Fin (d+1) => eventually_supply hb d u.val f p)
  filter_upwards [hall, hj, hw, (level_top b d).eventually (eventually_ge_atTop 204)]
    with r h hr hu hn
  intro L hL hU m pool
  obtain ⟨hm, hc⟩ := h ⟨w r, Nat.lt_succ_of_le hu⟩ _ hr.le L hL hU m
    (stageSize_ge d _ _ (by omega))
  have spec (q : ℕ) (hq : q ∈ pool) :=
    conditioningPool_spec (pow_pos hL (w r)) hm hq
  refine ⟨conditioningPool_budget _ _ _ _ ?_, ?_, ?_⟩
  · simpa using (Nat.pow_le_pow_left (Nat.le_succ (2 * L)) f).trans_lt hc
  · intro q hq
    obtain ⟨ha, _, hq', hl, he⟩ := spec q hq
    exact ⟨ha, hq', hl, he⟩
  · intro q hq q' hq' _
    have hbound (a : ℕ) (ha : a ∈ pool) : (a:ℝ) ≤ 2 * (m:ℝ) := by
      exact_mod_cast (Nat.le_mul_of_pos_right a (pow_pos hL (w r))).trans
        (spec a ha).2.2.2.2.2
    obtain ⟨h0, hδ, _⟩ := radius_spec d (level b d r) (j r) z
    have hε := h0.trans_le hδ
    have h1 := hbound q hq
    have h2 := hbound q' hq'
    refine le_trans ?_ (stage_separation hr hn)
    change _ ≤ 2 * stageError d (level b d r) (j r) * (2 * (m:ℝ)) * (2 * (m:ℝ))
    gcongr

end Q484.Scales
