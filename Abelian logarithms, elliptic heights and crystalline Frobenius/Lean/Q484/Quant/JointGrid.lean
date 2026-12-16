import Q484.Quant.PowerLevel
import Q484.Quant.JetTransport
import Q484.Main.Dimension

namespace Q484.Quant
open Filter Q484.Main Q484.Readout Q484.Stopping Q484.Criterion Q484.Tensor MvPolynomial

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] {r u : ℕ} {E : ℝ} {z : ι → K}

set_option maxHeartbeats 1200000 in
theorem QuantitativeInput.joint_grid (x : QuantitativeInput r u E z)
    (b D : ℕ) (hb : 1 ≤ b) (hd : 1 ≤ D) (hr : 0 < r)
    {a A β L : ℝ} (ha : 0 < a) (hA : 1 ≤ A) (hβ : 0 < β) (hβ' : β < 1) (hl : 0 < L)
    {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix ι ι ℂ) (hu : IsUnit U.det) (v : ι → ℂ) :
    ∃ C : ℝ, 0 < C ∧ ScaleBound b u C ∧ ∀ j : ℕ, j < u →
      let M := fun n => powerLevel C (x.powerStage A n (u - 1)) j
      let N := fun n => naturalLevel C (x.powerStage A n (u - 1)) j
      ∀ (m : ℕ → ℕ) (Λ : ℕ → ℝ) (W : ℕ → Submodule ℂ (PowerSpace ι (Fintype.card ι * r))),
      (∀ᶠ n in atTop, M n ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ 2 * M n) →
      (∀ᶠ n in atTop, 0 < Λ n ∧ x.powerStage A n j ≤ Real.log (Λ n) ∧
        Real.log (Λ n) ≤ 3 * x.powerStage A n j) →
      (∀ᶠ n in atTop, ∀ w : ι → ℂ, ∀ y ∈ W n, tensorShear (Fintype.card ι * r) w y ∈ W n) →
      (∀ᶠ n in atTop, Metric.infDist (sample (Fintype.card ι * r) τ U v)
        (W n : Set _) ≤ ((2:ℝ)^((N n)^5))⁻¹) →
      ∀ᶠ n in atTop, coeffHeight (x.f n) ≤ (m n : ℝ) ∧
        Λ n ^ (2*b) ≤ (m n : ℝ) ^ ((1:ℝ)/20) ∧
        2 ≤ Module.finrank ℂ (W n) ∧
        (∀ w : Fin (Fintype.card ι * r) → Letter ι,
          localPair 1 ((2:ℝ) ^ (-30 * ((m n : ℝ) *
            stageD β L (x.powerStage A n j) ^ ((1 + x.θ) * a))))
            (pureCoordinates _ (jetDirection ι K) w)
            (aeval z (jetTensor _ (fun i => (x.a n i : ℚ)) (jetDirection ι ℚ)
              (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) w))) ∧
        ∀ t : ℕ, 0 < t → t ≤ (m n)^D →
        ∀ T : TraceData (aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))) (W n) (x.form n)
          (fun _ : Option (ι → Fin t) => 1)
          (fun i => aeval (gridPoint (x.a n) i) (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)))
          (gridJet (Fintype.card ι * r) τ U (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) (x.a n))
          none ((2:ℝ)^((m n)^4))⁻¹, ¬ TraceCongruences T := by
  have hk := Nat.mul_pos (Fintype.card_pos (α := ι)) hr
  obtain ⟨C,hC,hScale,hlevel⟩ := x.powerLevels b hb (by exact_mod_cast hk) ha hA hβ hβ' hl
  refine ⟨C,hC,hScale,?_⟩
  intro j hj M N m Λ W hm hΛ hs hclose
  obtain ⟨hmt,hdta⟩ := (hlevel j hj).2 m Λ hm hΛ
  have ht : Tendsto N atTop atTop :=
    (naturalLevel_tendsto hC j).comp
      (x.powerStage_tendsto (zero_lt_one.trans_le hA) (show u - 1 < u by omega))
  have hdim : ∀ᶠ n in atTop, ∀ Z : Submodule ℂ (PowerSpace ι (Fintype.card ι * r)),
      (∀ w : ι → ℂ, ∀ y ∈ Z, tensorShear (Fintype.card ι * r) w y ∈ Z) →
      Metric.infDist (sample (Fintype.card ι * r) τ U v) (Z : Set _) ≤
        ((2:ℝ)^(n^5))⁻¹ → 2 ≤ Module.finrank ℂ Z := by
    generalize Fintype.card ι * r = k at hk ⊢
    cases k with
    | zero => omega
    | succ k => exact eventually_two_samples hτ hu v k (show (0 : ι → ℂ) ≠ 1 from zero_ne_one)
  filter_upwards [hm,hmt.eventually (eventually_ge_atTop 1),hdta,hs,hclose,
    ht.eventually hdim,ht.eventually (x.jet_exclusion hτ U hu.ne_zero v D)]
    with n hmn hm1 hdata hsn hcn htwo hex
  have hlo : N n ≤ m n := Nat.ceil_le.mpr hmn.1
  have hhi : m n ≤ 2 * N n := by
    have hlow : M n ≤ (N n : ℝ) := Nat.le_ceil _
    have hi : (m n : ℝ) ≤ 2 * (N n : ℝ) := by linarith [hmn.2]
    exact_mod_cast hi
  have hp : (m n : ℝ) ≤ (m n : ℝ)^D := by
    simpa using pow_le_pow_right₀ (by exact_mod_cast hm1 : (1:ℝ) ≤ m n) hd
  exact ⟨hdata.1,hdata.2.1,htwo _ hsn hcn,hdata.2.2,
    hex (m n) hlo hhi n (hdata.1.trans hp) (W n) hsn hcn⟩

end Q484.Quant

