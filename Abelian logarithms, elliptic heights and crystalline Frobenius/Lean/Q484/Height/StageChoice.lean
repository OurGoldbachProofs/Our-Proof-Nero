import Q484.Height.StageSym

namespace Q484.Height
open Q484.Stopping Q484.Readout Q484.Crystal

theorem markNormalized_scalar_one {I J : Type} (fst snd : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (u : I → ℂ × ℂ) (c : J → ℂ) (hU : U.det = 1) :
    markNormalized fst snd e n U v z u c .scalar = 1 := hU

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
theorem pure_stage_first (k : ℕ) (w : σ → ℂ) (a : σ) :
    ‖w a‖^k ≤ ‖pureCoordinates k w‖ := by
  have h : pureCoordinates k w (fun _ => a) = w a ^ k := by
    simp [pureCoordinates]
  rw [← norm_pow, ← h]
  exact norm_le_pi_norm _ _

theorem pure_stage_choice (k : ℕ) (w : σ → ℂ) (a : σ)
    (H : ℕ → ℤ) (ε δ : ℕ → ℝ) (R N : ℕ → ℕ)
    (d : ℕ) (hd : d = Fintype.card (Fin k → σ))
    (hR : ∀ j ≤ d, 1 ≤ R j) (hb : ∀ j ≤ d, ∀ l < j, H l ≤ (R j : ℤ))
    (hδ : ∀ j ≤ d, 0 ≤ δ j) (he : ∀ j ≤ d, ∀ l < j, ε l ≤ δ j)
    (budget : ∀ j ≤ d, (d:ℝ) * ((d.factorial:ℝ) * ((R j:ℝ)+1)^d * δ j) ≤
      ((2:ℝ)^((N j)^5))⁻¹)
    (terminal : ((2:ℝ)^((N d)^5))⁻¹ < ‖w a‖^k) :
    let h := pureCoordinates k w
    let F := stageForms (symmetryForms (σ) k) h H ε
    ∃ j < d, equationSpace ℂ (F (j+1)) = equationSpace ℂ (F j) ∧
      equationSpace ℚ (F (j+1)) = equationSpace ℚ (F j) ∧
      Metric.infDist h (equationSpace ℂ (F j) : Set _) ≤ ((2:ℝ)^((N j)^5))⁻¹ ∧
      ∀ f : (Fin k → σ) → ℤ, (∀ y, |f y| ≤ H j) →
        ‖integralForm ℂ f h‖ < ε j → ∀ v ∈ equationSpace ℂ (F j), integralForm ℂ f v = 0 := by
  intro h F
  have near (j : ℕ) (hj : j ≤ d) :
      ∃ v ∈ equationSpace ℂ (F j), ‖h-v‖ ≤ ((2:ℝ)^((N j)^5))⁻¹ := by
    obtain ⟨v,hv,he'⟩ := pure_stage_distance k w H ε j (R j) (δ j)
      (hR j hj) (hb j hj) (hδ j hj) (he j hj)
    refine ⟨v,hv,le_trans ?_ (budget j hj)⟩
    simpa only [hd] using he'
  obtain ⟨v,hv,herr⟩ := near d le_rfl
  obtain ⟨j,hj,hc,hq,hf⟩ := stopped_equations (symmetryForms (σ) k) h H ε d
    hd.ge ⟨v,hv,herr.trans_lt (terminal.trans_le (pure_stage_first k w a))⟩
  obtain ⟨y,hy,hy'⟩ := near j hj.le
  refine ⟨j,hj,hc,hq,?_,hf⟩
  exact (Metric.infDist_le_dist_of_mem hy).trans (by rwa [dist_eq_norm])

end Q484.Height


