import Q484.Quant.StageLevel
import Q484.Quant.JetScale

namespace Q484.Quant
open Filter Q484.Main Q484.Readout Q484.Tensor MvPolynomial

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
  {r u : ℕ} {E : ℝ} {z : ι → K}

theorem QuantitativeInput.levels (x : QuantitativeInput r u E z)
    (b : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ ((Fintype.card ι * r : ℕ) : ℝ))
    {a A β L : ℝ} (ha : 0 < a) (hA : 1 ≤ A)
    (hβ : 0 < β) (hβ' : β < 1) (hl : 0 < L)
    (y : ℕ → ℕ → ℝ) (h0 : ∀ n, y n 0 = A * Real.log (coeffHeight (x.f n)))
    (step : ∀ n j, 1 ≤ j → j < u → y n j = (y n (j - 1)) ^
      (((1 + x.θ) * ((Fintype.card ι * r : ℕ) : ℝ) + x.ε) * ((u - j : ℕ) : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ScaleBound b u C ∧ ∀ j : ℕ, j < u → ∀ m Λ : ℕ → ℝ,
      (∀ᶠ n in atTop, 0 < Λ n ∧ y n j ≤ Real.log (Λ n) ∧ Real.log (Λ n) ≤ 3*y n j ∧
        ((2:ℝ) ^ (C * y n (u - 1))) ^ (1 / (100:ℝ) ^ j) ≤ m n ∧
        m n ≤ 2 * (((2:ℝ) ^ (C * y n (u - 1))) ^ (1 / (100:ℝ) ^ j))) →
      Tendsto m atTop atTop ∧
      ∀ᶠ n in atTop, coeffHeight (x.f n) ≤ m n ∧
        Λ n ^ (2*b) ≤ m n ^ ((1:ℝ)/20) ∧
        ∀ w : Fin (Fintype.card ι * r) → Letter ι,
          localPair 1 ((2:ℝ) ^ (-30 * (m n * stageD β L (y n j) ^ ((1 + x.θ) * a))))
            (pureCoordinates _ (jetDirection ι K) w)
            (aeval z (jetTensor _ (fun i => (x.a n i : ℚ)) (jetDirection ι ℚ)
              (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) w)) := by
  obtain ⟨C,hC,hScale,hlevel⟩ := stage_level b u hb
  refine ⟨C,hC,hScale,?_⟩
  intro j hj m Λ hr
  have hc : 1 ≤ (1 + x.θ) * ((Fintype.card ι * r : ℕ) : ℝ) + x.ε :=
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right x.ht.le) hk).trans
      (le_add_of_nonneg_right x.he.le)
  have hy : ∀ᶠ n in atTop, 1 ≤ y n 0 ∧ Real.log (coeffHeight (x.f n)) ≤ y n 0 := by
    filter_upwards [(Real.tendsto_log_atTop.comp x.hH).eventually (eventually_ge_atTop 1)]
      with n hn
    rw [h0]
    exact ⟨one_le_mul_of_one_le_of_one_le hA hn,le_mul_of_one_le_left (zero_le_one.trans hn) hA⟩
  have hmono : ∀ᶠ n in atTop, Real.log (coeffHeight (x.f n)) ≤ y n j := by
    filter_upwards [hy] with n hn
    have aux (i : ℕ) (hi : i < u) : y n 0 ≤ y n i := by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        have hprev := ih (by omega)
        have hcast : (1:ℝ) ≤ ((u - (i+1) : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ u - (i+1) by omega)
        rw [step n (i+1) (by omega) hi, Nat.add_sub_cancel]
        refine hprev.trans ?_
        simpa using Real.rpow_le_rpow_of_exponent_le (hn.1.trans hprev)
          (one_le_mul_of_one_le_of_one_le hc hcast)
    exact hn.2.trans (aux j hj)
  have hyj := tendsto_atTop_mono' atTop hmono (Real.tendsto_log_atTop.comp x.hH)
  have hdata : ∀ᶠ n in atTop, coeffHeight (x.f n) ≤ m n ∧
      Real.log (m n) ≤ (C+1) * Real.log 2 * y n (u-1) ∧
      Λ n ^ (2*b) ≤ m n ^ ((1:ℝ)/20) ∧
      1 ≤ stageD β L (y n j) ∧ stageD β L (y n j) ≤ m n := by
    filter_upwards [hy,hmono,hr,hyj.eventually (stageD_le_level hβ hβ' hl)]
      with n hn hlower hrange haux
    obtain ⟨h1,h2⟩ := stage_le_final hc hn.1 (step n) hj
    obtain ⟨hp,hlo,hhi,hm,hm'⟩ := hrange
    obtain ⟨h3,h4,h5⟩ := hlevel j hj.le _ _ _ _ h1 h2 hp hlo hhi hm hm'
    have hm0 : 0 < m n := lt_of_lt_of_le (by positivity) hm
    have hh : 0 < coeffHeight (x.f n) := lt_of_lt_of_le (by norm_num) (coeffHeight_min _)
    exact ⟨(Real.log_le_log_iff hh hm0).mp (hlower.trans h3), h4,h5,haux _ hm0 h3⟩
  have hm := tendsto_atTop_mono' atTop (hdata.mono fun _ h => h.1) x.hH
  refine ⟨hm,?_⟩
  have hjets := x.scaled_jets m (fun n => stageD β L (y n j)) y ha
    (zero_lt_one.trans_le hA) hm (hdata.mono fun _ h => h.2.2.2)
    (hdata.mono fun _ h => h.2.1) h0 step
  exact (hdata.and hjets).mono fun _ h => ⟨h.1.1,h.1.2.2.1,h.2⟩

end Q484.Quant

