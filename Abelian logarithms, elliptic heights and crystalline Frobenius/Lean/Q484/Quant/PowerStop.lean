import Q484.Quant.StageEnvelope
import Q484.Quant.ShortStop
import Q484.Main.StageSequence

namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Readout Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def powerForms (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (v : ι → ℂ)
    (C Y : ℝ) (y : ℕ → ℝ) :=
  stageForms (symmetryForms (Letter ι) k) (sample k τ U v)
    (fun i => (⌊(2:ℝ)^(4*y i)⌋₊ : ℤ)) (fun i => stageError 1 (naturalLevel C Y (i+1)) 0)

theorem power_stop (k : ℕ) {τ : ℂ} (ht : τ ≠ 0) (U : Matrix ι ι ℂ) (v : ι → ℂ)
    (u : ℕ) (hu : Module.finrank ℂ (equationSpace ℂ (symmetryForms (Letter ι) k)) ≤ u)
    {b : ℕ} (hb : 1 ≤ b) {C : ℝ} (hc : 0 < C) (hs : ScaleBound b u C) :
    ∀ᶠ Y : ℝ in atTop, ∀ y : ℕ → ℝ, (∀ i < u, y i ≤ Y) →
      let F := powerForms k τ U v C Y y
      ∃ j < u, Module.finrank ℂ (equationSpace ℂ (F j)) ≤ u-j ∧
        equationSpace ℂ (F (j+1)) = equationSpace ℂ (F j) ∧
        equationSpace ℚ (F (j+1)) = equationSpace ℚ (F j) ∧
        Metric.infDist (sample k τ U v) (equationSpace ℂ (F j) : Set _) ≤
          ((2:ℝ)^((naturalLevel C Y j)^5))⁻¹ ∧
        ∀ f : (Fin k → Letter ι) → ℤ, (∀ i, |f i| ≤ (⌊(2:ℝ)^(4*y j)⌋₊ : ℤ)) →
          ‖integralForm ℂ f (sample k τ U v)‖ < stageError 1 (naturalLevel C Y (j+1)) 0 →
          ∀ z ∈ equationSpace ℂ (F j), integralForm ℂ f z = 0 := by
  let d := Fintype.card (Fin k → Letter ι)
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.mpr ht) k)
    (show (2:ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow] at hN
  have htend := naturalLevel_tendsto hc u
  filter_upwards [eventually_ge_atTop (4:ℝ),htend.eventually (eventually_ge_atTop N),
    htend.eventually (eventually_ge_atTop 4),htend.eventually (eventually_ge_atTop d),
    htend.eventually (eventually_ge_atTop (d*d.factorial))] with Y hY hn h4 hd hf
  intro y hy F
  have hanti := level_antitone hc (by linarith : 0 ≤ Y)
  refine short_stop k τ U v (fun i => (⌊(2:ℝ)^(4*y i)⌋₊ : ℤ))
    (fun i => stageError 1 (naturalLevel C Y (i+1)) 0)
    (fun i => ((2:ℝ)^((naturalLevel C Y i)^10))⁻¹)
    (fun _ => 2^naturalLevel C Y u) (naturalLevel C Y) d rfl u hu
    (fun _ _ => one_le_pow₀ (by decide)) ?_ (fun _ _ => by positivity) ?_ ?_ ?_
  · intro j hj i hi
    exact form_envelope hb hc hs hY (hy i (hi.trans_le hj))
  · intro j hj i hi
    simp only [stageError,stageSize,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one]
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (hanti (Nat.succ_le_of_lt hi)) _)
  · intro j hj
    have hR := Nat.pow_le_pow_right (n:=2) (by decide) (hanti hj)
    exact stage_budget _ _ _ (hd.trans (hanti hj)) (h4.trans (hanti hj))
      ((hf.trans (Nat.lt_two_pow_self (n:=naturalLevel C Y u)).le).trans hR) hR
  · refine lt_of_le_of_lt ?_ hN
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (hn.trans (Nat.le_self_pow (by decide : 5 ≠ 0) _))

end Q484.Quant
