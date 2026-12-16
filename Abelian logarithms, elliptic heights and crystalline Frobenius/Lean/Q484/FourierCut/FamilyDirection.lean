import Q484.Tubes.RealDirection
open Filter Topology Q484.Tubes
namespace Q484.FourierCut

theorem family_direction {g : ℕ} (t₀ : ℝ) (x : Fin (g+1) → ℝ)
    (h : ℝ × (Fin (g+1) → ℂ) → ℂ)
    (hf : ∀ᶠ p in 𝓝 (t₀, complexify x), ContinuousAt h p ∧
      AnalyticAt ℂ (fun z => h (p.1,z)) p.2)
    (hne : ¬ (fun y => h (t₀, complexify y)) =ᶠ[𝓝 x] 0) :
    ∃ (e : (Fin (g+1) → ℝ) ≃L[ℝ] ((Fin g → ℝ) × ℝ))
      (H : (ℝ × (Fin g → ℝ)) × ℂ → ℂ),
      (∀ (t : ℝ) (p : (Fin g → ℝ) × ℝ), H ((t,p.1),(p.2 : ℂ)) = h (t,complexify (e.symm p))) ∧
      (∀ᶠ p in 𝓝 ((t₀,(e x).1),((e x).2 : ℂ)), ContinuousAt H p ∧
        AnalyticAt ℂ (fun z => H (p.1,z)) p.2) ∧
      ¬ (fun z => H ((t₀,(e x).1),z)) =ᶠ[𝓝 ((e x).2 : ℂ)] 0 := by
  obtain ⟨v,hv,hn⟩ := exists_nonzero_real_line g x (fun z => h (t₀,z)) hf.self_of_nhds.2 hne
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
  let Q := fun p : (ℝ × (Fin g → ℝ)) × ℂ => (p.1.1, P (p.1.2,p.2))
  have hQ : Continuous Q := by
    unfold Q
    exact continuous_fst.fst.prodMk (hc.comp (continuous_fst.snd.prodMk continuous_snd))
  refine ⟨e, h ∘ Q, fun t p => congrArg (fun z => h (t,z)) (hP p), ?_, ?_⟩
  · have ht := hQ.tendsto ((t₀,(e x).1),((e x).2 : ℂ))
    have heq : Q ((t₀,(e x).1),((e x).2 : ℂ)) = (t₀,complexify x) := by
      unfold Q
      dsimp only
      rw [hP (e x), e.symm_apply_apply]
    rw [heq] at ht
    filter_upwards [ht.eventually hf] with p hp
    have hs : AnalyticAt ℂ (fun z => P (p.1.2,z)) p.2 := by
      change AnalyticAt ℂ (fun z : ℂ => complexify (e.symm (p.1.2,0)) + z • complexify v) p.2
      fun_prop
    exact ⟨hp.1.comp hQ.continuousAt, hp.2.comp_of_eq hs rfl⟩
  · intro hz
    apply hn
    have ht : Tendsto (fun z : ℂ => (↑(e x).2 : ℂ) + z) (𝓝 0) (𝓝 ((e x).2 : ℂ)) := by
      have hc0 : Continuous (fun z : ℂ => ((e x).2 : ℂ) + z) := by fun_prop
      simpa only [add_zero] using hc0.tendsto (0 : ℂ)
    filter_upwards [ht.eventually hz] with z hz'
    change h (t₀, complexify x + z • complexify v) = 0
    have h0 := hP (e x)
    rw [e.symm_apply_apply] at h0
    change h (t₀, complexify (e.symm ((e x).1,0)) + (((e x).2 : ℂ) + z) • complexify v) = 0 at hz'
    rw [add_smul, ← add_assoc] at hz'
    rw [← h0]
    exact hz'

end Q484.FourierCut




