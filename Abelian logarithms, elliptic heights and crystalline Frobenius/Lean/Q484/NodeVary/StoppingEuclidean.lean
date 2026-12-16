import Q484.General.Selection

namespace Q484.NodeVary
open Filter Q484.Main Q484.Scales Q484.Stopping
variable {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem euclidean_loss (x v : κ → ℂ) {d : ℕ}
    (hd : d = Fintype.card κ) (hd1 : 1 ≤ d) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ κ) - WithLp.toLp 2 v‖ ≤ (d:ℝ) * ‖x-v‖ := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  change ∑ i, ‖(x-v) i‖ ^ 2 ≤ _
  calc
    _ ≤ ∑ _i : κ, ‖x-v‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (x-v) i) _
    _ = (d:ℝ) * ‖x-v‖ ^ 2 := by simp [hd]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by exact_mod_cast hd1) (by decide)) (sq_nonneg _)

/-- Apply the factorial budget in dimension d+1. Its extra factor absorbs
the change from the maximum norm to the Euclidean norm. -/
private theorem extra_budget (d R N : ℕ) (hd : d+1 ≤ N) (hn : 4 ≤ N)
    (hc : (d+1)*(d+1).factorial ≤ 2^N) (hr : R ≤ 2^N) :
    (d:ℝ) * ((d:ℝ) * ((d.factorial:ℝ) * ((R:ℝ)+1)^d * ((2:ℝ)^(N^10))⁻¹)) ≤
      ((2:ℝ)^(N^5))⁻¹ := by
  refine le_trans ?_ (stage_budget (d+1) R N hd hn hc hr)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  simp only [mul_assoc]
  have hpow : ((R:ℝ)+1)^d ≤ ((R:ℝ)+1)^(d+1) :=
    pow_le_pow_right₀ (by simp) (Nat.le_succ d)
  gcongr <;> linarith

theorem stoppingEuclidean (x : κ → ℂ) (G : Set (κ → ℤ))
    (hG : ∀ f ∈ G, ∀ i, (f i).natAbs ≤ 1)
    (hz : ∀ f ∈ G, integralForm ℂ f x = 0)
    {b d : ℕ} (hd : d = Fintype.card κ) (hb : 0 < b) :
    ∀ᶠ r in atTop, ∀ j < d, ∃ v ∈ equationSpace ℂ
      (General.stageSystem x G d (level b d) (cutoff b) r j),
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ κ) - WithLp.toLp 2 v‖ ≤
        ((2:ℝ)^((stageSize d (level b d r) j)^5))⁻¹ := by
  filter_upwards [eventually_ge_atTop 1, (level_top b d).eventually (eventually_ge_atTop 4),
    (level_top b d).eventually (eventually_ge_atTop (d+1)),
    (level_top b d).eventually (eventually_ge_atTop ((d+1)*(d+1).factorial))]
    with r hr hn4 hnd hnf
  intro j hj
  let n := level b d r
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 4) hn4
  have hge := stageSize_ge d n j hn1
  have hR := Nat.pow_le_pow_right (n := 2) (by decide) hge
  obtain ⟨v,hv,he⟩ := General.sample_stage x G hG hz (cutoff b r) (stageError d n) j
    (2^n) (((2:ℝ)^((stageSize d n j)^10))⁻¹) (one_le_pow₀ (by decide))
    (by
      intro l hl
      simpa [n] using cutoff_le hb hr (hl.trans hj).le)
    (by positivity) (by
      intro l hl
      apply inv_anti₀ (by positivity)
      apply pow_le_pow_right₀ (by norm_num)
      exact Nat.pow_le_pow_left (stageSize_anti d n hn1 (Nat.succ_le_of_lt hl)) _)
  refine ⟨v,hv,(euclidean_loss x v hd (by omega)).trans ?_⟩
  rw [← hd] at he
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg d)).trans
    (extra_budget d _ _ (hnd.trans hge) (hn4.trans hge)
      ((hnf.trans (Nat.lt_two_pow_self (n := n)).le).trans hR) hR)

end Q484.NodeVary
