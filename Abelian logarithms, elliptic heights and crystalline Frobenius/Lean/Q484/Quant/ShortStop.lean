import Q484.Main.StopSpace

namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Readout

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Only the symmetric rank controls the number of stages. The pivot
estimate still uses the dimension of the full tensor space. -/
theorem short_stop (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (b : ι → ℂ)
    (H : ℕ → ℤ) (ε δ : ℕ → ℝ) (R N : ℕ → ℕ)
    (d : ℕ) (hd : d = Fintype.card (Fin k → Letter ι))
    (u : ℕ) (hu : Module.finrank ℂ (equationSpace ℂ (symmetryForms (Letter ι) k)) ≤ u)
    (hR : ∀ j ≤ u, 1 ≤ R j) (hb : ∀ j ≤ u, ∀ l < j, H l ≤ (R j : ℤ))
    (hδ : ∀ j ≤ u, 0 ≤ δ j) (he : ∀ j ≤ u, ∀ l < j, ε l ≤ δ j)
    (budget : ∀ j ≤ u, (d:ℝ) * ((d.factorial:ℝ) * ((R j:ℝ)+1)^d * δ j) ≤
      ((2:ℝ)^((N j)^5))⁻¹)
    (terminal : ((2:ℝ)^((N u)^5))⁻¹ < ‖τ‖^k) :
    let h := sample k τ U b
    let F := stageForms (symmetryForms (Letter ι) k) h H ε
    ∃ j < u, Module.finrank ℂ (equationSpace ℂ (F j)) ≤ u - j ∧
      equationSpace ℂ (F (j+1)) = equationSpace ℂ (F j) ∧
      equationSpace ℚ (F (j+1)) = equationSpace ℚ (F j) ∧
      Metric.infDist h (equationSpace ℂ (F j) : Set _) ≤ ((2:ℝ)^((N j)^5))⁻¹ ∧
      ∀ f : (Fin k → Letter ι) → ℤ, (∀ y, |f y| ≤ H j) →
        ‖integralForm ℂ f h‖ < ε j → ∀ v ∈ equationSpace ℂ (F j), integralForm ℂ f v = 0 := by
  intro h F
  have near (j : ℕ) (hj : j ≤ u) :
      ∃ v ∈ equationSpace ℂ (F j), ‖h-v‖ ≤ ((2:ℝ)^((N j)^5))⁻¹ := by
    obtain ⟨v,hv,he'⟩ := sample_stage k τ U b H ε j (R j) (δ j)
      (hR j hj) (hb j hj) (hδ j hj) (he j hj)
    refine ⟨v,hv,le_trans ?_ (budget j hj)⟩
    simpa only [hd] using he'
  have hzero : F 0 = symmetryForms (Letter ι) k := by
    ext f
    simp [F, stageForms]
  have hdim : Module.finrank ℂ (equationSpace ℂ (F 0)) ≤ u := by
    rw [hzero]
    exact hu
  have hne : equationSpace ℂ (F u) ≠ ⊥ := by
    intro eq
    obtain ⟨v,hv,herr⟩ := near u le_rfl
    rw [eq, Submodule.mem_bot] at hv
    have hlt : ‖h-v‖ < ‖h‖ := herr.trans_lt (terminal.trans_le (sample_first k τ U b))
    simpa [hv] using hlt
  obtain ⟨j,hj,hc,_,hrank⟩ := Q484.Criterion.first_stopping_index
    (fun i => equationSpace ℂ (F i)) u hdim
    (fun i _ => stage_desc (symmetryForms (Letter ι) k) h H ε ℂ (Nat.le_succ i)) hne
  refine ⟨j,hj,hrank,hc,?_,?_,?_⟩
  · ext v
    rw [equationSpace_rat, equationSpace_rat, hc]
  · obtain ⟨y,hy,hy'⟩ := near j hj.le
    exact (Metric.infDist_le_dist_of_mem hy).trans (by rwa [dist_eq_norm])
  · intro f hf heval v hv
    rw [← hc] at hv
    exact (equationSpace_iff _ _ _).mp hv f (Or.inr ⟨j,Nat.lt_succ_self _,hf,heval⟩)

end Q484.Quant
