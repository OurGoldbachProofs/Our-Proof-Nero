import Q484.Tubes.RealLine
import Q484.Tubes.RealSplit
open Filter Topology

namespace Q484.Tubes

noncomputable def complexify {d : ℕ} (x : Fin d → ℝ) : Fin d → ℂ := fun i => (x i : ℂ)

theorem real_direction {g : ℕ} (x : Fin (g+1) → ℝ) (f : (Fin (g+1) → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f (complexify x))
    (hne : ¬ (f ∘ complexify) =ᶠ[𝓝 x] 0) :
    ∃ (e : (Fin (g+1) → ℝ) ≃L[ℝ] ((Fin g → ℝ) × ℝ))
      (h : (Fin g → ℝ) × ℂ → ℂ),
      (∀ p : (Fin g → ℝ) × ℝ, h (p.1, (p.2 : ℂ)) = f (complexify (e.symm p))) ∧
      (∀ᶠ p in 𝓝 ((e x).1, ((e x).2 : ℂ)), ContinuousAt h p ∧
        AnalyticAt ℂ (fun z => h (p.1,z)) p.2) ∧
      ¬ (fun z => h ((e x).1,z)) =ᶠ[𝓝 ((e x).2 : ℂ)] 0 := by
  obtain ⟨v,hv,hn⟩ := exists_nonzero_real_line g x f hf hne
  obtain ⟨e,he⟩ := exists_real_split hv
  let P := fun p : (Fin g → ℝ) × ℂ =>
    complexify (e.symm (p.1,0)) + p.2 • complexify v
  have hP (p : (Fin g → ℝ) × ℝ) : P (p.1,(p.2 : ℂ)) = complexify (e.symm p) := by
    have eq : e.symm (p.1,0) + p.2 • v = e.symm p := by
      apply e.injective
      rw [map_add, map_smul, he, e.apply_symm_apply, e.apply_symm_apply]
      simp
    rw [← eq]
    ext i
    simp [P, complexify]
  have hc : Continuous P := by
    unfold P complexify
    fun_prop
  refine ⟨e, f ∘ P, fun p => congrArg f (hP p), ?_, ?_⟩
  · have h0 : AnalyticAt ℂ f (P ((e x).1, ((e x).2 : ℂ))) := by
      rwa [hP (e x), e.symm_apply_apply]
    filter_upwards [hc.continuousAt.eventually h0.eventually_analyticAt] with p hp
    have hs : AnalyticAt ℂ (fun z => P (p.1,z)) p.2 := by
      change AnalyticAt ℂ (fun z : ℂ => complexify (e.symm (p.1,0)) + z • complexify v) p.2
      fun_prop
    have hcomp := hp.comp_of_eq hs rfl
    exact ⟨hp.continuousAt.comp hc.continuousAt, hcomp⟩
  · intro hz
    apply hn
    have ht : Tendsto (fun z : ℂ => (↑(e x).2 : ℂ) + z) (𝓝 0) (𝓝 ((e x).2 : ℂ)) := by
      have hc0 : Continuous (fun z : ℂ => ((e x).2 : ℂ) + z) := by fun_prop
      simpa only [add_zero] using hc0.tendsto (0 : ℂ)
    filter_upwards [ht.eventually hz] with z hz'
    change f (complexify x + z • complexify v) = 0
    have h0 := hP (e x)
    rw [e.symm_apply_apply] at h0
    change f (complexify (e.symm ((e x).1,0)) + (((e x).2 : ℂ) + z) • complexify v) = 0 at hz'
    rw [add_smul, ← add_assoc] at hz'
    rw [← h0]
    exact hz'

end Q484.Tubes



