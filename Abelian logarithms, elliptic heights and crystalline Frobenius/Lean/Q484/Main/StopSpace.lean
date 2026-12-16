import Q484.Main.Orbit
import Q484.Stopping.Distance
import Q484.Stopping.Symmetry

namespace Q484.Main
open Q484.Stopping Q484.Readout
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem symmetric_form_bound {σ : Type} [DecidableEq σ] {k : ℕ}
    {f : (Fin k → σ) → ℤ} (hf : f ∈ symmetryForms σ k) (y : Fin k → σ) :
    (f y).natAbs ≤ 1 := by
  obtain ⟨x, π, rfl⟩ := hf
  simp only [Pi.sub_apply, Pi.single_apply]
  split_ifs <;> decide

theorem sample_first (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (b : ι → ℂ) :
    ‖τ‖^k ≤ ‖sample k τ U b‖ := by
  let w : Fin k → Letter ι := fun _ => .inl ()
  have he : sample k τ U b w = τ^k := by
    change (∏ _ : Fin k, τ) = _
    simp
  rw [← norm_pow, ← he]
  exact norm_le_pi_norm _ w

/-- Distance to a stage defined by symmetry and all previously admitted
small integral forms. No pivot or minor is supplied by the caller. -/
theorem sample_stage (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (b : ι → ℂ)
    (H : ℕ → ℤ) (ε : ℕ → ℝ) (j R : ℕ) (δ : ℝ)
    (hR : 1 ≤ R) (hb : ∀ l < j, H l ≤ (R : ℤ))
    (hδ : 0 ≤ δ) (he : ∀ l < j, ε l ≤ δ) :
    let d := Fintype.card (Fin k → Letter ι)
    let h := sample k τ U b
    ∃ v ∈ equationSpace ℂ (stageForms (symmetryForms (Letter ι) k) h H ε j),
      ‖h-v‖ ≤ (d : ℝ) * ((d.factorial : ℝ) * ((R:ℝ)+1)^d * δ) := by
  intro d h
  apply stage_distance _ _ _ _ _ _ _ _ _ hδ he
  · intro g hg
    have h0 := pure_symmetric ℂ k h H ε (periodVector τ U b)
    exact (equationSpace_iff _ _ _).mp h0 g (Or.inl hg)
  · intro g hg y
    rcases hg with hsym | ⟨l, hl, hnorm, _⟩
    · exact (symmetric_form_bound hsym y).trans hR
    · have hle := (hnorm y).trans (hb l hl)
      have hh : ((g y).natAbs : ℤ) ≤ (R : ℤ) := by
        rw [Int.natCast_natAbs]
        exact hle
      exact_mod_cast hh

theorem choose_stage (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (b : ι → ℂ)
    (H : ℕ → ℤ) (ε δ : ℕ → ℝ) (R N : ℕ → ℕ)
    (d : ℕ) (hd : d = Fintype.card (Fin k → Letter ι))
    (hR : ∀ j ≤ d, 1 ≤ R j) (hb : ∀ j ≤ d, ∀ l < j, H l ≤ (R j : ℤ))
    (hδ : ∀ j ≤ d, 0 ≤ δ j) (he : ∀ j ≤ d, ∀ l < j, ε l ≤ δ j)
    (budget : ∀ j ≤ d, (d:ℝ) * ((d.factorial:ℝ) * ((R j:ℝ)+1)^d * δ j) ≤
      ((2:ℝ)^((N j)^5))⁻¹)
    (terminal : ((2:ℝ)^((N d)^5))⁻¹ < ‖τ‖^k) :
    let h := sample k τ U b
    let F := stageForms (symmetryForms (Letter ι) k) h H ε
    ∃ j < d, equationSpace ℂ (F (j+1)) = equationSpace ℂ (F j) ∧
      equationSpace ℚ (F (j+1)) = equationSpace ℚ (F j) ∧
      Metric.infDist h (equationSpace ℂ (F j) : Set _) ≤ ((2:ℝ)^((N j)^5))⁻¹ ∧
      ∀ f : (Fin k → Letter ι) → ℤ, (∀ y, |f y| ≤ H j) →
        ‖integralForm ℂ f h‖ < ε j → ∀ v ∈ equationSpace ℂ (F j), integralForm ℂ f v = 0 := by
  intro h F
  have near (j : ℕ) (hj : j ≤ d) :
      ∃ v ∈ equationSpace ℂ (F j), ‖h-v‖ ≤ ((2:ℝ)^((N j)^5))⁻¹ := by
    obtain ⟨v,hv,he'⟩ := sample_stage k τ U b H ε j (R j) (δ j)
      (hR j hj) (hb j hj) (hδ j hj) (he j hj)
    refine ⟨v,hv,le_trans ?_ (budget j hj)⟩
    simpa only [hd] using he'
  obtain ⟨v,hv,herr⟩ := near d le_rfl
  obtain ⟨j,hj,hc,hq,hf⟩ := stopped_equations (symmetryForms (Letter ι) k) h H ε d
    hd.ge ⟨v,hv,herr.trans_lt (terminal.trans_le (sample_first k τ U b))⟩
  obtain ⟨y,hy,hy'⟩ := near j hj.le
  refine ⟨j,hj,hc,hq,?_,hf⟩
  exact (Metric.infDist_le_dist_of_mem hy).trans (by rwa [dist_eq_norm])

end Q484.Main
