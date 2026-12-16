import Q484.Quant.MovingPaper
import Q484.Quant.StageMonotone
import Q484.Quant.SmallLevel

namespace Q484.Quant
open Filter Q484.Scales Q484.Main Q484.Readout Q484.Tensor MvPolynomial
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] {r u : ℕ} {E : ℝ} {z : ι → K}

set_option maxHeartbeats 1700000 in
/-- The rounded degree used by the single-place comparison is allowed at
any positive precision exponent. The stage may depend on the polynomial. -/
theorem QuantitativeInput.SmallValue.receiver {x : QuantitativeInput r u E z}
    (hs : x.SmallValue) (hr : 0 < r)
    {A C β L : ℝ} {b : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) (hC : ScaleBound b u C)
    (hβ : 0 < β) (hβ' : β < 1) (hl : 0 < L)
    {j m : ℕ → ℕ} (hm : ∀ᶠ n in atTop, j n < u ∧
      powerLevel C (x.powerStage A n (u-1)) (j n) ≤ (m n : ℝ) ∧
      (m n : ℝ) ≤ 2 * powerLevel C (x.powerStage A n (u-1)) (j n)) :
    let D := fun n => ⌈stageD β L (x.powerStage A n (j n))⌉₊
    PaperScale m D ∧ ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop,
      let P := (m n : ℝ) * (D n : ℝ) ^ t
      coeffHeight (x.f n) ≤ (m n : ℝ) ∧
      ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))‖ ≤ (2:ℝ)^(-40*P) ∧
      ∀ w : Fin (Fintype.card ι * r) → Letter ι,
        localPair 1 ((2:ℝ)^(-30*P)) (pureCoordinates _ (jetDirection ι K) w)
          (aeval z (jetTensor _ (fun i => (x.a n i : ℚ)) (jetDirection ι ℚ)
            (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) w)) := by
  intro D
  have hk : 1 ≤ ((Fintype.card ι * r : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card ι * r from Nat.mul_pos Fintype.card_pos hr)
  have hp : PaperScale m D := x.moving_paper hk hA hb hC hβ hβ' hl hm
  refine ⟨hp,?_⟩
  intro t ht
  obtain ⟨C',_,hc,level⟩ := stage_level b u hb
  have heq : C' = C := hc.1.trans hC.1.symm
  subst C'
  have hu : 0 < u := by obtain ⟨n,h⟩ := hm.exists; exact Nat.zero_lt_of_lt h.1
  have hy := (x.moving_stage hk hA (show (0:ℝ) ≤ 4 by norm_num) j
    (hm.mono fun _ h => h.1)).1
  have bounds : ∀ᶠ n in atTop, coeffHeight (x.f n) ≤ (m n:ℝ) ∧
      (1 ≤ (D n:ℝ) ∧ (D n:ℝ) ≤ (m n:ℝ)) ∧
      Real.log (m n:ℝ) ≤ (C+1)*Real.log 2 * x.powerStage A n (u-1) := by
    filter_upwards [hm, x.powerStage_monotone hr hu hA, hp.m_top.eventually
      (eventually_gt_atTop 0), hy.eventually (stageD_le_level hβ hβ' hl)] with n h hmono hpos hd
    have hbase := hmono.1 (show 0 ∈ Set.Iio u from hu) (show j n ∈ Set.Iio u from h.1)
      (Nat.zero_le _)
    have h1 : 1 ≤ x.powerStage A n (j n) := (by norm_num : (1:ℝ) ≤ 4).trans
      (hmono.2.2.trans hbase)
    obtain ⟨hlo,hhi,_⟩ := level (j n) h.1.le _ _ _ (m n) h1 (hmono.2.1 _ h.1)
      (Real.exp_pos (x.powerStage A n (j n))) (Real.log_exp _).ge
      (by rw [Real.log_exp]; linarith) h.2.1 h.2.2
    have hmp : 0 < (m n:ℝ) := by exact_mod_cast hpos
    obtain ⟨hd₁,hd₂⟩ := hd _ hmp hlo
    have hc₁ : 1 ≤ coeffHeight (x.f n) := (by norm_num : (1:ℝ) ≤ 2).trans (coeffHeight_min _)
    refine ⟨(Real.log_le_log_iff (zero_lt_one.trans_le hc₁) hmp).mp ?_,
      ⟨hd₁.trans (Nat.le_ceil _),Nat.cast_le.mpr (Nat.ceil_le.mpr hd₂)⟩,hhi⟩
    rw [QuantitativeInput.powerStage] at hbase
    exact (le_mul_of_one_le_left (Real.log_nonneg hc₁) hA).trans (hbase.trans hlo)
  have hθ := add_pos zero_lt_one x.ht
  have jets := x.scaled_jets (fun n => (m n : ℝ)) (fun n => (D n : ℝ))
    (x.powerStage A) (div_pos ht hθ) (zero_lt_one.trans_le hA)
    (tendsto_natCast_atTop_atTop.comp hp.m_top) (bounds.mono fun _ h => h.2.1)
    (bounds.mono fun _ h => h.2.2) (fun n => by rw [QuantitativeInput.powerStage])
    (fun n i hi _ => x.powerStage_step A n i hi)
  rw [mul_div_cancel₀ _ hθ.ne'] at jets
  have small := hs.powerLevel_bound hb hk (div_pos (show 0 < 2*t by positivity) hθ)
    hA hβ hβ' hl hC
  rw [mul_div_cancel₀ _ hθ.ne'] at small
  filter_upwards [hm,bounds,jets,small, (hy.eventually
    ((stageD_top hβ hl).eventually (eventually_ge_atTop 2)))] with n hn bd hj hs' hD
  refine ⟨bd.1,(hs' _ hn.1 _ hn.2.1 hn.2.2).trans ?_,hj⟩
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply mul_le_mul_of_nonpos_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let d := stageD β L (x.powerStage A n (j n))
  change 2 ≤ d at hD
  have hd : 0 ≤ d := by linarith
  have hlift : (D n:ℝ) ≤ d^2 :=
    (Nat.ceil_lt_add_one hd).le.trans (by nlinarith)
  rw [Real.rpow_mul hd, Real.rpow_two]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) hlift ht.le

#print axioms QuantitativeInput.SmallValue.receiver
end Q484.Quant
