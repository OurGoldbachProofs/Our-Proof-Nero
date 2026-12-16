import Q484.Quant.SmallInput
import Q484.Quant.PowerLevel

namespace Q484.Quant
open Filter MvPolynomial Asymptotics

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
  {r u : ℕ} {E : ℝ} {z : ι → K}

private theorem scaled_small {x : QuantitativeInput r u E z}
    (hs : x.SmallValue)
    (m D : ℕ → ℝ) (y : ℕ → ℕ → ℝ) {a A L : ℝ}
    (ha : 0 < a) (hA : 0 < A)
    (hm : Tendsto m atTop atTop)
    (hD : ∀ᶠ n in atTop, 1 ≤ D n ∧ D n ≤ m n)
    (hsize : ∀ᶠ n in atTop, Real.log (m n) ≤ L * y n (u - 1))
    (h0 : ∀ n, y n 0 = A * Real.log (coeffHeight (x.f n)))
    (hstep : ∀ n j, 1 ≤ j → j < u → y n j = (y n (j - 1)) ^
      (((1 + x.θ) * ((Fintype.card ι * r : ℕ) : ℝ) + x.ε) * ((u - j : ℕ) : ℝ))) :
    ∀ᶠ n in atTop, ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))‖ ≤
      (2 : ℝ) ^ (-40 * (m n * D n ^ ((1 + x.θ) * a))) := by
  let t := (1 + x.θ) * a
  let e := ((1 + x.θ) * ((Fintype.card ι * r : ℕ) : ℝ) + x.ε) ^ (u - 1) *
    ((u - 1).factorial : ℝ)
  have ht := mul_pos (add_pos zero_lt_one x.ht) ha
  have hP : ∀ᶠ n in atTop, m n ≤ m n * D n ^ t := by
    filter_upwards [hD] with n h
    exact le_mul_of_one_le_right (zero_le_one.trans (h.1.trans h.2))
      (Real.one_le_rpow h.1 ht.le)
  have he : 0 < e := by
    have ht' := x.ht
    have he' := x.he
    have hfac : 0 < ((u - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    unfold e
    positivity
  apply hs.unscaled he x.gap (fun n => m n * D n ^ t)
    ((tendsto_atTop_mono' atTop hP hm).eventually (eventually_gt_atTop 0))
  refine Asymptotics.IsBigO.of_bound ((1 + t) * L * A ^ e) ?_
  filter_upwards [hD,hsize,hP] with n hd hsize' hp
  have hm1 := hd.1.trans hd.2
  have hn := Real.log_nonneg (show 1 ≤ coeffHeight (x.f n) from
    le_trans (by norm_num : (1 : ℝ) ≤ 2) (coeffHeight_min _))
  have hy : y n (u - 1) = A ^ e * Real.log (coeffHeight (x.f n)) ^ e := by
    rw [recurrence_last (by rw [h0]; exact mul_nonneg hA.le hn) (hstep n), h0,
      Real.mul_rpow hA.le hn]
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (hm1.trans hp))]
  rw [abs_of_nonneg (Real.rpow_nonneg hn _)]
  rw [Real.log_mul (zero_lt_one.trans_le hm1).ne'
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hd.1) _).ne',
    Real.log_rpow (zero_lt_one.trans_le hd.1)]
  calc
    _ ≤ Real.log (m n) + t * Real.log (m n) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.log_le_log (zero_lt_one.trans_le hd.1) hd.2) ht.le)
    _ = (1+t) * Real.log (m n) := by ring
    _ ≤ (1+t) * (L * y n (u - 1)) := mul_le_mul_of_nonneg_left hsize'
      (add_nonneg zero_le_one ht.le)
    _ = _ := by rw [hy]; simp only [e, mul_assoc]

/-- Apply the small-value estimate just once at the upper endpoint of
each interval. This makes the estimate uniform in the integer level. -/
theorem QuantitativeInput.SmallValue.powerLevel_bound {x : QuantitativeInput r u E z}
    (hs : x.SmallValue) {b : ℕ} (hb : 1 ≤ b)
    (hk : 1 ≤ ((Fintype.card ι * r : ℕ) : ℝ))
    {a A β L C : ℝ} (ha : 0 < a) (hA : 1 ≤ A)
    (hβ : 0 < β) (hβ' : β < 1) (hl : 0 < L) (hScale : ScaleBound b u C) :
    ∀ᶠ n in atTop, ∀ j < u, ∀ m : ℕ,
      powerLevel C (x.powerStage A n (u - 1)) j ≤ (m : ℝ) →
      (m : ℝ) ≤ 2 * powerLevel C (x.powerStage A n (u - 1)) j →
      ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))‖ ≤
        (2 : ℝ) ^ (-40 * ((m : ℝ) * stageD β L (x.powerStage A n j) ^ ((1 + x.θ) * a))) := by
  obtain ⟨C',hC',hScale',hlevel⟩ := stage_level b u hb
  have hCC : C' = C := hScale'.1.trans hScale.1.symm
  subst C'
  have hc : 1 ≤ (1 + x.θ) * ((Fintype.card ι * r : ℕ) : ℝ) + x.ε :=
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right x.ht.le) hk).trans
      (le_add_of_nonneg_right x.he.le)
  simp only [← Finset.mem_range]
  rw [eventually_all_finset]
  intro j hj
  have hj' := Finset.mem_range.mp hj
  let m := fun n => 2 * powerLevel C (x.powerStage A n (u - 1)) j
  have hA' := zero_lt_one.trans_le hA
  have ht := x.powerStage_tendsto hA' (show u - 1 < u by omega)
  have hm : Tendsto m atTop atTop :=
    ((powerLevel_tendsto hC' j).comp ht).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have data : ∀ᶠ n in atTop,
      (1 ≤ stageD β L (x.powerStage A n j) ∧ stageD β L (x.powerStage A n j) ≤ m n) ∧
        Real.log (m n) ≤ (C + 1) * Real.log 2 * x.powerStage A n (u - 1) := by
    filter_upwards [(x.powerStage_tendsto hA' (show 0 < u by omega)).eventually
      (eventually_ge_atTop 1),
      (x.powerStage_tendsto hA' hj').eventually (stageD_le_level hβ hβ' hl)] with n hn hd
    obtain ⟨h1,h2⟩ := stage_le_final hc hn
      (fun i hi _ => x.powerStage_step A n i hi) hj'
    have hpos : 0 < powerLevel C (x.powerStage A n (u - 1)) j := by
      unfold powerLevel
      positivity
    have hlow := le_mul_of_one_le_left hpos.le (show (1 : ℝ) ≤ 2 by norm_num)
    obtain ⟨h3,h4,_⟩ := hlevel j hj'.le _ _ _ (m n) h1 h2
      (Real.exp_pos (x.powerStage A n j)) (by rw [Real.log_exp])
      (by rw [Real.log_exp]; linarith) hlow le_rfl
    exact ⟨hd _ (hpos.trans_le hlow) h3, h4⟩
  have hsmall := scaled_small hs m (fun n => stageD β L (x.powerStage A n j))
    (x.powerStage A) ha hA' hm (data.mono fun _ h => h.1)
    (data.mono fun _ h => h.2) (fun n => by rw [powerStage])
    (fun n i hi _ => x.powerStage_step A n i hi)
  filter_upwards [hsmall, data] with n hn hd
  intro k _ hk'
  exact hn.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right hk'
      (Real.rpow_nonneg (zero_le_one.trans hd.1.1) _)) (by norm_num)))

end Q484.Quant
