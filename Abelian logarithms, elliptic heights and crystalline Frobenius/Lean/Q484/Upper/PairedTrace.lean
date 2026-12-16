import Q484.Upper.Paired
import Q484.Upper.Trace

namespace Q484.Upper
open Q484.Criterion Q484.Readout NumberField
open scoped NumberField Classical

theorem pairedTrace {F G J : Type} [Field F] [NumberField F] [Fintype J]
    (cover : CenteredDiscCover F)
    (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (hI : I ≠ 0)
    (f : G → (F →ₐ[ℚ] ℂ)) (hf : Function.Injective f)
    (i : F) (hi : ∀ g, f g i = Complex.I) (s : Finset G) (e : G) (he : e ∉ s)
    (A : J → F) (Y : J → ℝ)
    (Z : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ J)
    (q : ℕ) (P δ M err : ℝ) (hP : 0 ≤ P) (hM : 0 ≤ M) (he' : 0 ≤ err)
    (budget : discCost I + q ≤ (s.card : ℝ) * (2 / (Module.finrank ℚ F : ℝ)) * (P / 3))
    (hin : ∀ σ ∈ paired f s, ‖embeddedArray A σ - Z σ‖ ≤ err)
    (hout : ∀ σ ∉ paired f s, Z σ = 0 ∧ ‖embeddedArray A σ‖ ≤ M)
    (realErr : ‖traceVector Y - traceVector (fun j => (f e (A j)).re)‖ ≤ δ) :
    ∃ ξ : F, ξ ∈ I ∧ (∀ σ ∈ paired f s, ‖σ ξ‖ ≤ (2 : ℝ) ^ (P / 3)) ∧
      ‖traceVector Y - rawVector ξ A - (-(∑ σ : F →ₐ[ℚ] ℂ, σ ξ • Z σ))‖ ≤
        δ + (Module.finrank ℚ F : ℝ) *
          ((2 : ℝ) ^ (-(q : ℝ)) * M + (2 : ℝ) ^ (P / 3) * err) := by
  obtain ⟨hcard, h₀, h₁⟩ := paired_card f hf i hi s e he
  have hne : conjEmbedding (f e) ≠ f e := by
    intro h
    have h' := congrArg (fun σ : F →ₐ[ℚ] ℂ => (σ i).im) h
    change -(f e i).im = (f e i).im at h'
    rw [hi, Complex.I_im] at h'
    norm_num at h'
  exact firstTraceApprox cover I hI A Y (f e) hne (↑(paired f s)) h₀ h₁ Z
    (fun σ => if σ ∈ paired f s then P / 3 else -(q : ℝ))
    (fun σ => by simp only [paired_conj])
    (paired_budget f s P _ q hP budget hcard) q P δ M err hM he'
    (fun σ h => ⟨if_pos h, hin σ h⟩) (fun σ h => ⟨if_neg h, hout σ h⟩) realErr

end Q484.Upper

