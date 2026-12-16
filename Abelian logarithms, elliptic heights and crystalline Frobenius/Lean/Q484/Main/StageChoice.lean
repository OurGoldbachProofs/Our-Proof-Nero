import Q484.Main.StageSequence

namespace Q484.Main
open Q484.Stopping Q484.Readout Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def stageSystem (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (b : ι → ℂ)
    (d : ℕ) (size : ℕ → ℕ) (H : ℕ → ℕ → ℤ) (n j : ℕ) : Set ((Fin k → Letter ι) → ℤ) :=
  stageForms (symmetryForms (Letter ι) k) (sample k τ U b) (H n) (stageError d (size n)) j

/-- There is one choice of the stopping index for each sufficiently large
input size. All conclusions hold on this same sequence, including the
rational and complex equalities and the integral separation test. -/
theorem stage_choice (k : ℕ) {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix ι ι ℂ) (b : ι → ℂ)
    (d : ℕ) (hd : d = Fintype.card (Fin k → Letter ι)) (H : ℕ → ℕ → ℤ)
    (size : ℕ → ℕ) (hs : Tendsto size atTop atTop)
    (hb : ∀ᶠ n in atTop, ∀ i < d, H n i ≤ (2:ℤ)^(size n)) :
    let F := stageSystem k τ U b d size H
    ∃ j : ℕ → ℕ, Tendsto (fun n => stageSize d (size n) (j n)) atTop atTop ∧
      ∀ᶠ n in atTop, j n < d ∧
        equationSpace ℂ (F n (j n+1)) = equationSpace ℂ (F n (j n)) ∧
        equationSpace ℚ (F n (j n+1)) = equationSpace ℚ (F n (j n)) ∧
        Metric.infDist (sample k τ U b) (equationSpace ℂ (F n (j n)) : Set _) ≤
          ((2:ℝ)^((stageSize d (size n) (j n))^5))⁻¹ ∧
        ∀ f : (Fin k → Letter ι) → ℤ, (∀ y, |f y| ≤ H n (j n)) →
          ‖integralForm ℂ f (sample k τ U b)‖ < stageError d (size n) (j n) →
          ∀ v ∈ equationSpace ℂ (F n (j n)), integralForm ℂ f v = 0 := by
  intro F
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((hs.eventually (eventual_stage k hτ U b d hd)).and hb)
  have useStage (n : ℕ) := (ha (max a n) (le_max_left ..)).1 (H (max a n))
    (ha (max a n) (le_max_left ..)).2
  choose j hj using useStage
  refine ⟨j, tendsto_atTop.2 ?_, ?_⟩
  · intro m
    filter_upwards [hs.eventually (eventually_ge_atTop m),
      hs.eventually (eventually_ge_atTop 1)] with n hn hn1
    exact hn.trans (stageSize_ge d (size n) _ hn1)
  · filter_upwards [eventually_ge_atTop a] with n hn
    have h := hj n
    rw [max_eq_right hn] at h
    exact h

end Q484.Main

