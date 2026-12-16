import Q484.Quant.Levels

namespace Q484.Quant
open Filter Q484.Main Q484.Readout Q484.Tensor MvPolynomial

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
  {r u : ℕ} {E : ℝ} {z : ι → K}

noncomputable def QuantitativeInput.powerStage (x : QuantitativeInput r u E z)
    (A : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => A * Real.log (coeffHeight (x.f n))
  | j + 1 => x.powerStage A n j ^
      (((1 + x.θ) * ((Fintype.card ι * r : ℕ) : ℝ) + x.ε) * ((u - (j + 1) : ℕ) : ℝ))

theorem QuantitativeInput.powerStage_step (x : QuantitativeInput r u E z)
    (A : ℝ) (n j : ℕ) (hj : 1 ≤ j) :
    x.powerStage A n j = x.powerStage A n (j - 1) ^
      (((1 + x.θ) * ((Fintype.card ι * r : ℕ) : ℝ) + x.ε) * ((u - j : ℕ) : ℝ)) := by
  cases j with
  | zero => omega
  | succ j => rw [powerStage, Nat.add_sub_cancel]

theorem QuantitativeInput.powerStage_tendsto (x : QuantitativeInput r u E z)
    {A : ℝ} (hA : 0 < A) {j : ℕ} (hj : j < u) :
    Tendsto (fun n => x.powerStage A n j) atTop atTop := by
  induction j with
  | zero =>
    simpa only [powerStage, Function.comp_apply] using
      (Real.tendsto_log_atTop.comp x.hH).const_mul_atTop hA
  | succ j ih =>
    have hc : 0 < (1 + x.θ) * ((Fintype.card ι * r : ℕ) : ℝ) + x.ε :=
      add_pos_of_nonneg_of_pos (mul_nonneg (add_nonneg zero_le_one x.ht.le)
        (Nat.cast_nonneg _)) x.he
    have hu : 0 < ((u - (j + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
    simp only [powerStage]
    exact (tendsto_rpow_atTop (mul_pos hc hu)).comp (ih (by omega))

noncomputable def powerLevel (C Y : ℝ) (j : ℕ) : ℝ :=
  ((2 : ℝ) ^ (C * Y)) ^ (1 / (100 : ℝ) ^ j)

noncomputable def naturalLevel (C Y : ℝ) (j : ℕ) : ℕ := ⌈powerLevel C Y j⌉₊

theorem powerLevel_tendsto {C : ℝ} (hC : 0 < C) (j : ℕ) :
    Tendsto (fun Y : ℝ => powerLevel C Y j) atTop atTop := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj : 0 < 1 / (100 : ℝ) ^ j := by positivity
  have ht : Tendsto (fun Y : ℝ => C * Y) atTop atTop :=
    tendsto_id.const_mul_atTop hC
  have hl : Tendsto (fun Y : ℝ => Real.log (powerLevel C Y j)) atTop atTop := by
    refine ((ht.atTop_mul_const h).const_mul_atTop hj).congr' ?_
    filter_upwards with Y
    rw [powerLevel, Real.log_rpow (by positivity), Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  refine (Real.tendsto_exp_atTop.comp hl).congr' ?_
  filter_upwards with Y
  exact Real.exp_log (by unfold powerLevel; positivity)

theorem naturalLevel_bounds {C Y : ℝ} (hC : 0 < C) (hY : 0 ≤ Y) (j : ℕ) :
    powerLevel C Y j ≤ (naturalLevel C Y j : ℝ) ∧
    (naturalLevel C Y j : ℝ) ≤ 2 * powerLevel C Y j := by
  have h : 1 ≤ powerLevel C Y j := Real.one_le_rpow
    (Real.one_le_rpow (by norm_num) (mul_nonneg hC.le hY)) (by positivity)
  unfold naturalLevel
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans (by linarith)⟩

theorem naturalLevel_tendsto {C : ℝ} (hC : 0 < C) (j : ℕ) :
    Tendsto (fun Y : ℝ => naturalLevel C Y j) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [(powerLevel_tendsto hC j).eventually (eventually_ge_atTop (k : ℝ))]
    with Y hY
  have hk : (k : ℝ) ≤ (naturalLevel C Y j : ℝ) := hY.trans (Nat.le_ceil _)
  exact_mod_cast hk

theorem QuantitativeInput.powerLevels (x : QuantitativeInput r u E z)
    (b : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ ((Fintype.card ι * r : ℕ) : ℝ))
    {a A β L : ℝ} (ha : 0 < a) (hA : 1 ≤ A)
    (hβ : 0 < β) (hβ' : β < 1) (hl : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ScaleBound b u C ∧ ∀ j : ℕ, j < u →
      let M := fun n => powerLevel C (x.powerStage A n (u - 1)) j
      (∀ᶠ n in atTop, M n ≤ (naturalLevel C (x.powerStage A n (u - 1)) j : ℝ) ∧
        (naturalLevel C (x.powerStage A n (u - 1)) j : ℝ) ≤ 2 * M n) ∧
      ∀ (m : ℕ → ℕ) (Λ : ℕ → ℝ),
      (∀ᶠ n in atTop, M n ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ 2 * M n) →
      (∀ᶠ n in atTop, 0 < Λ n ∧ x.powerStage A n j ≤ Real.log (Λ n) ∧
        Real.log (Λ n) ≤ 3 * x.powerStage A n j) →
      Tendsto m atTop atTop ∧
      ∀ᶠ n in atTop, coeffHeight (x.f n) ≤ (m n : ℝ) ∧
        Λ n ^ (2*b) ≤ (m n : ℝ) ^ ((1:ℝ)/20) ∧
        ∀ w : Fin (Fintype.card ι * r) → Letter ι,
          localPair 1 ((2:ℝ) ^ (-30 * ((m n : ℝ) *
            stageD β L (x.powerStage A n j) ^ ((1 + x.θ) * a))))
            (pureCoordinates _ (jetDirection ι K) w)
            (aeval z (jetTensor _ (fun i => (x.a n i : ℚ)) (jetDirection ι ℚ)
              (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) w)) := by
  obtain ⟨C,hC,hScale,h⟩ := x.levels b hb hk ha hA hβ hβ' hl (x.powerStage A)
    (fun n => by rw [powerStage]) (fun n j hj _ => x.powerStage_step A n j hj)
  refine ⟨C,hC,hScale,?_⟩
  intro j hj M
  constructor
  · have hy := x.powerStage_tendsto (zero_lt_one.trans_le hA)
      (show u - 1 < u by omega)
    exact (hy.eventually (eventually_ge_atTop 0)).mono fun _ hn => naturalLevel_bounds hC hn j
  intro m Λ hm hΛ
  obtain ⟨ht,hdata⟩ := h j hj (fun n => (m n : ℝ)) Λ
    ((hΛ.and hm).mono fun _ hn => ⟨hn.1.1,hn.1.2.1,hn.1.2.2,hn.2⟩)
  refine ⟨tendsto_atTop.2 fun k => ?_,hdata⟩
  filter_upwards [ht.eventually (eventually_ge_atTop (k : ℝ))] with n hn
  exact_mod_cast hn

end Q484.Quant

