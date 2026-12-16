import Q484.QuantFull.Stopped
namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Readout Filter
open scoped Classical
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] {r u : ℕ} {E : ℝ} {z : ι → K}

omit [Nonempty ι] in
theorem powerNear (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (v : ι → ℂ)
    {b : ℕ} (hb : 1 ≤ b) {C : ℝ} (hc : 0 < C) (hs : ScaleBound b u C) :
    ∀ᶠ Y : ℝ in atTop, ∀ y : ℕ → ℝ, (∀ i < u, y i ≤ Y) →
      ∀ j ≤ u, Metric.infDist (sample k τ U v)
        (equationSpace ℂ (powerForms k τ U v C Y y j) : Set _) ≤
          ((2:ℝ)^((naturalLevel C Y j)^5))⁻¹ := by
  let d := Fintype.card (Fin k → Letter ι)
  have htend := naturalLevel_tendsto hc u
  filter_upwards [eventually_ge_atTop (4:ℝ),htend.eventually (eventually_ge_atTop 4),
    htend.eventually (eventually_ge_atTop d),
    htend.eventually (eventually_ge_atTop (d*d.factorial))] with Y hY h4 hd hf
  intro y hy j hj
  have hanti := level_antitone hc (by linarith : 0 ≤ Y)
  have hR := Nat.pow_le_pow_right (n:=2) (by decide) (hanti hj)
  have budget := stage_budget _ _ _ (hd.trans (hanti hj)) (h4.trans (hanti hj))
    ((hf.trans (Nat.lt_two_pow_self (n:=naturalLevel C Y u)).le).trans hR) hR
  obtain ⟨w,hw,hw'⟩ := sample_stage k τ U v (fun i => (⌊(2:ℝ)^(4*y i)⌋₊ : ℤ))
    (fun i => stageError 1 (naturalLevel C Y (i+1)) 0) j (2^naturalLevel C Y u)
    ((2:ℝ)^((naturalLevel C Y j)^10))⁻¹ (one_le_pow₀ (by decide))
    (fun i hi => form_envelope hb hc hs hY (hy i (hi.trans_le hj))) (by positivity)
    (by
      intro i hi
      simp only [stageError,stageSize,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one]
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (hanti (Nat.succ_le_of_lt hi)) _))
  exact (Metric.infDist_le_dist_of_mem hw).trans (by rw [dist_eq_norm]; exact hw'.trans budget)

set_option maxHeartbeats 1800000 in
theorem stopped_of_conditioned (x : QuantitativeInput r u E z) (hr : 0 < r) (hu : 0 < u)
    {A C : ℝ} {b : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) (hc : 0 < C) (hs : ScaleBound b u C)
    {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix ι ι ℂ) (v : ι → ℂ) (p : ℕ) (j q : ℕ → ℕ) :
    let k := Fintype.card ι * r
    let y := fun n => x.powerStage A n (j n)
    let Y := fun n => x.powerStage A n (u-1)
    let F := fun n => powerForms k τ U v C (Y n) (x.powerStage A n) (j n)
    let P := fun n => primeWindowSet ⌊y n⌋₊
    let m := fun n => sampledIndex (F n) (P n) (q n)
    (∀ᶠ n in atTop, j n < u ∧
      Module.finrank ℂ (equationSpace ℂ (F n)) ≤ u - j n ∧
      ConditionedAt (fun _ : Fin k => (Sum.inl () : Letter ι)) (sample k τ U v)
        (F n) (P n) p k (naturalLevel C (Y n) (j n)) (q n) ∧
      powerLevel C (Y n) (j n) ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ 2 * powerLevel C (Y n) (j n)) →
    Stopped x A C τ U v p j q m := by
  intro k y Y F P m h
  have hY := x.powerStage_tendsto (zero_lt_one.trans_le hA) (show u-1 < u by omega)
  obtain ⟨a,ha⟩ := eventually_atTop.mp (stage_rank k hτ U v)
  unfold Stopped
  filter_upwards [h,x.powerStage_monotone hr hu hA,hY.eventually (powerNear k τ U v hb hc hs),
    ((naturalLevel_tendsto hc u).comp hY).eventually (eventually_ge_atTop a),
    hY.eventually (eventually_ge_atTop 0)] with n hn hmono hnear hl hpos
  have close := hnear _ hmono.2.1 (j n) hn.1.le
  have hn' : a ≤ naturalLevel C (Y n) (j n) := hl.trans (level_antitone hc hpos hn.1.le)
  refine ⟨hn.1,rfl,hn.2.1,close,?_,(ha _ hn' (F n) close).1,hn.2.2⟩
  exact stage_rows (sample k τ U v) (x.powerStage A n)
    (fun i => stageError 1 (naturalLevel C (Y n) (i+1)) 0) hmono.1 (le_refl 4) hn.1.le

#print axioms stopped_of_conditioned
end Q484.Quant
