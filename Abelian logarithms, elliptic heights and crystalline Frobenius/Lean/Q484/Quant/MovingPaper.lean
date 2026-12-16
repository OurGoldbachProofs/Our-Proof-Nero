import Q484.Quant.StagePaper
import Q484.Quant.MovingStage
import Q484.Quant.DivisionCost

namespace Q484.Quant
open Filter Q484.Scales

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
  {r u : ℕ} {E : ℝ} {z : ι → K}

set_option maxHeartbeats 1100000 in
theorem QuantitativeInput.moving_paper (x : QuantitativeInput r u E z)
    (hk : 1 ≤ ((Fintype.card ι * r : ℕ) : ℝ))
    {A C β L : ℝ} {b : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) (hC : ScaleBound b u C)
    (hβ : 0 < β) (hβ' : β < 1) (hl : 0 < L)
    {j m : ℕ → ℕ} (hs : ∀ᶠ n in atTop, j n < u ∧
      powerLevel C (x.powerStage A n (u-1)) (j n) ≤ (m n : ℝ) ∧
      (m n : ℝ) ≤ 2 * powerLevel C (x.powerStage A n (u-1)) (j n)) :
    PaperScale m (fun n => ⌈stageD β L (x.powerStage A n (j n))⌉₊) := by
  obtain ⟨C',hc',sc,level⟩ := stage_level b u hb
  have heq := sc.1.trans hC.1.symm
  subst C'
  let c := (1 + x.θ) * ((Fintype.card ι * r : ℕ) : ℝ) + x.ε
  let e := c ^ (u-1) * ((u-1).factorial : ℝ)
  have hc : 1 ≤ c := (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right x.ht.le) hk).trans (le_add_of_nonneg_right x.he.le)
  have he : 0 ≤ e := mul_nonneg (pow_nonneg (zero_le_one.trans hc) _) (Nat.cast_nonneg _)
  have hu : 0 < u := by obtain ⟨n,h⟩ := hs.exists; exact Nat.zero_lt_of_lt h.1
  have hy := (x.moving_stage hk hA (show (0 : ℝ) ≤ 4 by norm_num) j
    (hs.mono fun _ h => h.1)).1
  have hm := power_index_tendsto hc'
    (x.powerStage_tendsto (zero_lt_one.trans_le hA) (show u - 1 < u by omega))
    (j := j) (m := m) (u := u) (hs.mono fun _ h => ⟨h.1,h.2.1⟩)
  refine bounded_stage_paper (e := e+1) hm hy hβ hβ' hl ?_
  filter_upwards [hs,hy.eventually (eventually_ge_atTop ((C+1)*Real.log 2)),
    (x.powerStage_tendsto (zero_lt_one.trans_le hA) hu).eventually (eventually_ge_atTop 1)]
    with n h hn h0
  have step := fun i (hi : 1 ≤ i) (_ : i < u) => x.powerStage_step A n i hi
  obtain ⟨h1,h2⟩ := stage_le_final hc h0 step h.1
  have hbase : x.powerStage A n 0 ≤ x.powerStage A n (j n) := by
    have aux (i : ℕ) (hi : i < u) : x.powerStage A n 0 ≤ x.powerStage A n i := by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        have hprev := ih (by omega)
        have hcast : 1 ≤ ((u-(i+1) : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ u-(i+1) by omega)
        rw [step (i+1) (by omega) hi, Nat.add_sub_cancel]
        refine hprev.trans ?_
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (h0.trans hprev)
          (one_le_mul_of_one_le_of_one_le hc hcast)
    exact aux _ h.1
  obtain ⟨hlo,hhi,_⟩ := level (j n) h.1.le _ _ _ (m n) h1 h2
    (Real.exp_pos (x.powerStage A n (j n))) (Real.log_exp _).ge
    (by rw [Real.log_exp]; linarith) h.2.1 h.2.2
  refine ⟨hlo,hhi.trans ?_⟩
  rw [recurrence_last (zero_le_one.trans h0) step, Real.rpow_add_one (by linarith : 0 < x.powerStage A n (j n)).ne',
    mul_comm _ (x.powerStage A n (j n))]
  exact mul_le_mul hn (Real.rpow_le_rpow (zero_le_one.trans h0) hbase he)
    (Real.rpow_nonneg (zero_le_one.trans h0) _) (zero_le_one.trans h1)

end Q484.Quant

