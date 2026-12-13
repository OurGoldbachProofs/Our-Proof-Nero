import SymAverageConditionalCore
open MeasureTheory Filter
namespace Sym.Average
variable {Ω K : Type*} [MeasurableSpace Ω] [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {P : Measure Ω} {μ : Measure K} [IsFiniteMeasure μ]
    {z : Ω → K}

theorem weak_orth_of_integral
    (U : Lp ℂ 2 P ≃ₗᵢ[ℂ] Lp ℂ 2 P) (u : Lp ℂ 2 P) {r : Ω → ℝ}
    (hu : ∀ᵐ x ∂P, u x = (r x : ℂ))
    (orth : ∀ b : K → ℂ, Measurable b → Integrable b μ → (∫ x, r x • b (z x) ∂P) = 0)
    (eigen : ∀ c : ℂ, ∀ f, U f = c • f → ∃ b : K → ℂ, Continuous b ∧ ∀ᵐ x ∂P, f x = b (z x)) :
    (∀ v : Lp ℂ 2 P, ∀ c : ℂ, U v = c • v → inner ℂ u v = 0) ∧
    (∀ v : Lp ℂ 2 P, ∀ c : ℂ, U.symm v = c • v → inner ℂ u v = 0) := by
  have step : ∀ v : Lp ℂ 2 P, ∀ c : ℂ, U v = c • v → inner ℂ u v = 0 := by
    intro v c hc
    obtain ⟨b,hb,hv⟩ := eigen c v hc
    have hi : Integrable b μ := by
      obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
      exact (integrable_const (μ := μ) C).mono hb.aestronglyMeasurable
        (Eventually.of_forall fun x => (hC x (Set.mem_univ x)).trans (Real.le_norm_self C))
    rw [L2.inner_def, ← orth b hb.measurable hi]
    apply integral_congr_ae
    filter_upwards [hu,hv] with x hx hy
    simp [hx,hy,RCLike.inner_apply,Complex.real_smul,mul_comm]
  refine ⟨step,?_⟩
  intro v c hc
  have h := congrArg U hc
  rw [U.apply_symm_apply,map_smul] at h
  by_cases hz : c = 0
  · rw [hz,zero_smul] at h
    rw [h,inner_zero_right]
  · apply step v c⁻¹
    have h' := congrArg (fun y => c⁻¹ • y) h
    simpa [smul_smul,hz] using h'.symm
#print axioms weak_orth_of_integral

theorem weak_orth [IsFiniteMeasure P] {S : Set Ω}
    (U : Lp ℂ 2 P ≃ₗᵢ[ℂ] Lp ℂ 2 P) (u : Lp ℂ 2 P)
    (hu : ∀ᵐ x ∂P, u x = ((S.indicator (fun _ => (1 : ℝ)) x - proj P z S (z x) : ℝ) : ℂ))
    (hz : MeasurePreserving z P μ) (hS : MeasurableSet S)
    (eigen : ∀ c : ℂ, ∀ f, U f = c • f → ∃ b : K → ℂ, Continuous b ∧ ∀ᵐ x ∂P, f x = b (z x)) :
    (∀ v : Lp ℂ 2 P, ∀ c : ℂ, U v = c • v → inner ℂ u v = 0) ∧
    (∀ v : Lp ℂ 2 P, ∀ c : ℂ, U.symm v = c • v → inner ℂ u v = 0) :=
  weak_orth_of_integral (μ := μ) (z := z)
    (r := fun x => S.indicator (fun _ => (1 : ℝ)) x - proj P z S (z x))
    U u hu (proj_orthogonal P hz hS) eigen

#print axioms weak_orth
end Sym.Average

