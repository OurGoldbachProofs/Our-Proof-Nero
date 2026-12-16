import Q484.Quant.Choices
import Q484.Quant.JointGrid
import Q484.Quant.JetTransport
import Q484.Main.Dimension

namespace Q484.Quant
open Filter Q484.Main Q484.Readout Q484.Stopping Q484.Criterion Q484.Tensor MvPolynomial

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] {r u : ℕ} {E : ℝ} {z : ι → K}

set_option maxHeartbeats 1200000 in
theorem QuantitativeInput.uniform_joint_grid (x : QuantitativeInput r u E z)
    (b D : ℕ) (hb : 1 ≤ b) (hd : 1 ≤ D) (hr : 0 < r)
    {a A β L : ℝ} (ha : 0 < a) (hA : 1 ≤ A) (hβ : 0 < β) (hβ' : β < 1) (hl : 0 < L)
    {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix ι ι ℂ) (hu : IsUnit U.det) (v : ι → ℂ) :
    ∃ C : ℝ, 0 < C ∧ ScaleBound b u C ∧ ∀ᶠ n in atTop, ∀ j ∈ Finset.range u,
      let M := powerLevel C (x.powerStage A n (u - 1)) j
      let N := naturalLevel C (x.powerStage A n (u - 1)) j
      ∀ (m : ℕ) (Λ : ℝ) (W : Submodule ℂ (PowerSpace ι (Fintype.card ι * r))),
      M ≤ (m : ℝ) → (m : ℝ) ≤ 2 * M →
      0 < Λ → x.powerStage A n j ≤ Real.log Λ → Real.log Λ ≤ 3 * x.powerStage A n j →
      (∀ w : ι → ℂ, ∀ y ∈ W, tensorShear (Fintype.card ι * r) w y ∈ W) →
      Metric.infDist (sample (Fintype.card ι * r) τ U v)
        (W : Set _) ≤ ((2:ℝ)^(N^5))⁻¹ →
        coeffHeight (x.f n) ≤ (m : ℝ) ∧
        Λ ^ (2*b) ≤ (m : ℝ) ^ ((1:ℝ)/20) ∧
        2 ≤ Module.finrank ℂ W ∧
        (∀ w : Fin (Fintype.card ι * r) → Letter ι,
          localPair 1 ((2:ℝ) ^ (-30 * ((m : ℝ) *
            stageD β L (x.powerStage A n j) ^ ((1 + x.θ) * a))))
            (pureCoordinates _ (jetDirection ι K) w)
            (aeval z (jetTensor _ (fun i => (x.a n i : ℚ)) (jetDirection ι ℚ)
              (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) w))) ∧
        ∀ t : ℕ, 0 < t → t ≤ m^D →
        ∀ T : TraceData (aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))) W (x.form n)
          (fun _ : Option (ι → Fin t) => 1)
          (fun i => aeval (gridPoint (x.a n) i) (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)))
          (gridJet (Fintype.card ι * r) τ U (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) (x.a n))
          none ((2:ℝ)^(m^4))⁻¹, ¬ TraceCongruences T := by
  obtain ⟨C,hC,hScale,h⟩ := x.joint_grid b D hb hd hr ha hA hβ hβ' hl hτ U hu v
  refine ⟨C,hC,hScale,?_⟩

  rw [eventually_all_finset]
  intro j hj
  have hj' := Finset.mem_range.mp hj
  let M := fun n => powerLevel C (x.powerStage A n (u - 1)) j
  let N := fun n => naturalLevel C (x.powerStage A n (u - 1)) j
  let Z := Submodule ℂ (PowerSpace ι (Fintype.card ι * r))
  let ok := fun (n : ℕ) (s : ℕ × ℝ × Z) =>
    (M n ≤ (s.1 : ℝ) ∧ (s.1 : ℝ) ≤ 2 * M n) ∧
    (0 < s.2.1 ∧ x.powerStage A n j ≤ Real.log s.2.1 ∧
      Real.log s.2.1 ≤ 3 * x.powerStage A n j) ∧
    (∀ w : ι → ℂ, ∀ y ∈ s.2.2, tensorShear (Fintype.card ι * r) w y ∈ s.2.2) ∧
    Metric.infDist (sample (Fintype.card ι * r) τ U v)
      (s.2.2 : Set _) ≤ ((2:ℝ)^((N n)^5))⁻¹
  let base : ℕ → ℕ × ℝ × Z := fun n => (N n, Real.exp (x.powerStage A n j), ⊤)
  have hok : ∀ᶠ n in atTop, ok n (base n) := by
    filter_upwards [(x.powerStage_tendsto (zero_lt_one.trans_le hA) hj').eventually
      (eventually_ge_atTop 0), (x.powerStage_tendsto (zero_lt_one.trans_le hA)
      (show u - 1 < u by omega)).eventually (eventually_ge_atTop 0)] with n hn ht
    refine ⟨naturalLevel_bounds hC ht j, ⟨Real.exp_pos _, ?_, ?_⟩,
      fun _ _ _ => Submodule.mem_top, ?_⟩
    · exact (Real.log_exp _).symm.le
    · change Real.log (Real.exp (x.powerStage A n j)) ≤ _
      rw [Real.log_exp]
      linarith
    · exact (Metric.infDist_le_dist_of_mem
        (show sample (Fintype.card ι * r) τ U v ∈
          ((⊤ : Submodule ℂ (PowerSpace ι (Fintype.card ι * r))) : Set _) from
          Submodule.mem_top)).trans (by rw [dist_self]; positivity)
  let result := fun (n : ℕ) (s : ℕ × ℝ × Z) =>
    let m := s.1
    let Λ := s.2.1
    let W := s.2.2
    coeffHeight (x.f n) ≤ (m : ℝ) ∧
        Λ ^ (2*b) ≤ (m : ℝ) ^ ((1:ℝ)/20) ∧
        2 ≤ Module.finrank ℂ W ∧
        (∀ w : Fin (Fintype.card ι * r) → Letter ι,
          localPair 1 ((2:ℝ) ^ (-30 * ((m : ℝ) *
            stageD β L (x.powerStage A n j) ^ ((1 + x.θ) * a))))
            (pureCoordinates _ (jetDirection ι K) w)
            (aeval z (jetTensor _ (fun i => (x.a n i : ℚ)) (jetDirection ι ℚ)
              (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) w))) ∧
        ∀ t : ℕ, 0 < t → t ≤ m^D →
        ∀ T : TraceData (aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))) W (x.form n)
          (fun _ : Option (ι → Fin t) => 1)
          (fun i => aeval (gridPoint (x.a n) i) (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)))
          (gridJet (Fintype.card ι * r) τ U (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) (x.a n))
          none ((2:ℝ)^(m^4))⁻¹, ¬ TraceCongruences T
  have hall := eventually_all_choices ok result base hok (fun f hf =>
    h j hj' (fun n => (f n).1) (fun n => (f n).2.1) (fun n => (f n).2.2)
      (hf.mono fun _ hn => hn.1) (hf.mono fun _ hn => hn.2.1)
      (hf.mono fun _ hn => hn.2.2.1) (hf.mono fun _ hn => hn.2.2.2))
  filter_upwards [hall] with n hn
  intro _ _ m Λ W hlo hhi hp hl1 hl2 hs hclose
  exact hn (m,Λ,W) ⟨⟨hlo,hhi⟩,⟨hp,hl1,hl2⟩,hs,hclose⟩

end Q484.Quant


