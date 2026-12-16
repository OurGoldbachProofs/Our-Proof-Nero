import Mathlib

namespace Q484.Rank

/-- The relative open image supplied by the rank calculation gives a chart.
Both coordinate maps have analytic extensions in the ambient coordinates. -/
theorem analytic_image (p : ℕ) [Fact p.Prime] {G ρ E : Type*}
    [TopologicalSpace G] [Fintype ρ] [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    (W U : Set G) (hw : W ⊆ U)
    (log : G → (ρ → ℚ_[p])) (exp : (ρ → ℚ_[p]) → G)
    (hl : Continuous log) (he : ContinuousOn exp (log '' U))
    (hinv : ∀ x ∈ U, exp (log x) = x)
    (c : G → E) (d : E → G) (hd : ∀ x ∈ U, d (c x) = x)
    (ha : AnalyticOnNhd ℚ_[p] (log ∘ d) (c '' U))
    (hb : AnalyticOnNhd ℚ_[p] (c ∘ exp) (log '' U))
    (n : ℕ)
    (hr : ∃ S : Submodule ℚ_[p] (ρ → ℚ_[p]), Module.finrank ℚ_[p] S = n ∧
      log '' W ⊆ (S : Set (ρ → ℚ_[p])) ∧ IsOpen {y : S | y.val ∈ log '' W}) :
    ∃ S : Submodule ℚ_[p] (ρ → ℚ_[p]), Module.finrank ℚ_[p] S = n ∧
      ∃ V : Set S, IsOpen V ∧ ∃ e : W ≃ₜ V,
      (∀ x : W, (e x).val.val = log x) ∧
      (∀ y : V, (e.symm y).val = exp y.val.val) ∧
      (∃ f : E → S, AnalyticOnNhd ℚ_[p] f (c '' U) ∧ ∀ x : W, f (c x) = (e x).val) ∧
      (∃ g : S → E, AnalyticOnNhd ℚ_[p] g V ∧ ∀ y : V, g y.val = c (e.symm y)) := by
  obtain ⟨S, hs, hsub, hopen⟩ := hr
  let V : Set S := {y | y.val ∈ log '' W}
  have hmem (y : V) : exp y.val.val ∈ W := by
    obtain ⟨x, hx, hxy⟩ := y.property
    rw [← hxy, hinv x (hw hx)]
    exact hx
  let e : W ≃ₜ V := {
    toFun := fun x => ⟨⟨log x, hsub ⟨x, x.property, rfl⟩⟩, ⟨x, x.property, rfl⟩⟩
    invFun := fun y => ⟨exp y.val.val, hmem y⟩
    left_inv := fun x => Subtype.ext (hinv x (hw x.property))
    right_inv := by
      intro y
      apply Subtype.ext
      apply Subtype.ext
      change log (exp y.val.val) = y.val.val
      obtain ⟨x, hx, hxy⟩ := y.property
      rw [← hxy, hinv x (hw hx)]
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact hl.comp continuous_subtype_val
    continuous_invFun := by
      apply Continuous.subtype_mk
      exact he.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        (fun y => Set.image_mono hw y.property)
  }
  refine ⟨S, hs, V, hopen, e, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := S.subtype.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    refine ⟨q.toContinuousLinearMap ∘ (log ∘ d), ?_, ?_⟩
    · intro x hx
      exact (q.toContinuousLinearMap.analyticAt _).comp (ha x hx)
    intro x
    simp only [Function.comp_apply, hd x (hw x.property)]
    exact DFunLike.congr_fun hq (e x).val
  · refine ⟨(c ∘ exp) ∘ S.subtypeL, ?_, fun _ => rfl⟩
    intro y hy
    exact (hb y.val (Set.image_mono hw hy)).comp (S.subtypeL.analyticAt y)

end Q484.Rank
