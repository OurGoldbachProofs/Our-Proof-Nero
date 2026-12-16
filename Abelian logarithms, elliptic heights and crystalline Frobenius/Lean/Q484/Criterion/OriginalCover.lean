import Q484.Readout.DiscCover

namespace Q484.Criterion

open NumberField Q484.Readout
open scoped NumberField

variable {F : Type} [Field F] [NumberField F]

/-- Fan–Wan 2612.01654v1, Lemma 5.2, pp.24–25, with finite balls
specified by a fractional ideal coset. Archimedean centers respect
complex conjugation and log radii are constant on conjugate pairs. -/
def CenteredDiscCover (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F, I ≠ 0 →
    ∀ (b : F) (c : (F →ₐ[ℚ] ℂ) → ℂ) (r : (F →ₐ[ℚ] ℂ) → ℝ),
      (∀ σ, c (conjEmbedding σ) = star (c σ)) →
      (∀ σ, r (conjEmbedding σ) = r σ) →
      discCost I ≤ ∑ σ, 1 / (Module.finrank ℚ F : ℝ) * r σ →
      ∃ a : F, a - b ∈ I ∧ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ a - c σ‖ ≤ (2 : ℝ) ^ r σ

theorem CenteredDiscCover.discCover (cover : CenteredDiscCover F) : DiscCover F := by
  intro I hn b r hr hc
  simpa only [sub_zero] using cover I hn b (fun _ => 0) r (by simp) hr hc

noncomputable def halfCenter (σ₀ σ : F →ₐ[ℚ] ℂ) : ℂ := by
  classical
  exact if σ = σ₀ ∨ σ = conjEmbedding σ₀ then 1 / 2 else 0

theorem halfCenter_conj (σ₀ σ : F →ₐ[ℚ] ℂ) :
    halfCenter σ₀ (conjEmbedding σ) = star (halfCenter σ₀ σ) := by
  classical
  have h : (conjEmbedding σ = σ₀ ∨ conjEmbedding σ = conjEmbedding σ₀) ↔
      (σ = σ₀ ∨ σ = conjEmbedding σ₀) := by
    constructor
    · rintro (h | h)
      · right
        simpa using congrArg (fun τ => conjEmbedding τ) h
      · left
        simpa using congrArg (fun τ => conjEmbedding τ) h
    · rintro (rfl | rfl) <;> simp
  simp only [halfCenter, h]
  split <;> norm_num

/-- The original multiplier in case (2), with one constant radius. -/
theorem originalCover (cover : CenteredDiscCover F)
    (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (hne : I ≠ 0)
    (q : ℕ) (hc : discCost I ≤ -(q : ℝ)) (σ₀ : F →ₐ[ℚ] ℂ) :
    ∃ ξ : F, ξ ∈ I ∧ ∀ σ : F →ₐ[ℚ] ℂ,
      ‖σ ξ - halfCenter σ₀ σ‖ ≤ (2 : ℝ) ^ (-(q : ℝ)) := by
  have hd : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have hw : (∑ _σ : F →ₐ[ℚ] ℂ, 1 / (Module.finrank ℚ F : ℝ) * (-(q : ℝ))) =
      -(q : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]
    field_simp
  simpa only [sub_zero] using cover I hne 0 (halfCenter σ₀) (fun _ => -(q : ℝ))
    (halfCenter_conj σ₀) (fun _ => rfl) (hc.trans_eq hw.symm)

end Q484.Criterion
