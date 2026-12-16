import Q484.Criterion.ConjugatePlaces
import Q484.Criterion.ShiftLattice
import Q484.Readout.ShiftIdeal
import Q484.Readout.ShiftFractional

namespace Q484.Readout
open NumberField Q484.Criterion
open scoped NumberField
noncomputable section

variable {F J : Type} [Field F] [NumberField F]

def shiftFraction (q : ℕ) (T : J → F) (ht : ∃ j, T j ≠ 0) :
    FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
  ⟨shiftIdeal q T, shift_isFractional q T ht _ (fun z hz => (mem_shiftIdeal q T z).mp hz)⟩

def discCost (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℝ :=
  Real.logb 2 (Module.finrank ℚ F : ℝ) +
    (Real.logb 2 |(NumberField.discr F : ℝ)| +
      Real.logb 2 (FractionalIdeal.absNorm I : ℝ)) / (Module.finrank ℚ F : ℝ)

/-- Fan–Wan 2612.01654v1, Lemma 5.2, pp.24–25, fractional ideal coset
form. Every complex place occurs twice with equal log radii and weight
one over the degree. This is an explicit external input. -/
def DiscCover (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F, I ≠ 0 →
    ∀ (b : F) (r : (F →ₐ[ℚ] ℂ) → ℝ), (∀ σ, r (conjEmbedding σ) = r σ) →
      discCost I ≤ ∑ σ, 1 / (Module.finrank ℚ F : ℝ) * r σ →
      ∃ a : F, a - b ∈ I ∧ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ a‖ ≤ (2 : ℝ) ^ r σ

theorem disc_select [Fintype J] (q : ℕ) (T : J → F)
    (R : Ideal (𝓞 F) → Subring F)
    (incl : ∀ M : Ideal (𝓞 F), M.IsMaximal → ∀ y : 𝓞 F,
      algebraMap (𝓞 F) F y ∈ R M)
    (cover : DiscCover F) (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (stable : ∀ σ, good (conjEmbedding σ) ↔ good σ)
    (d cost u v : ℝ) (hd : d = (Module.finrank ℚ F : ℝ))
    (hcost : ∀ ht : ∃ j, T j ≠ 0, discCost (shiftFraction q T ht) ≤ cost)
    (b : F) (r : (F →ₐ[ℚ] ℂ) → ℝ)
    (hr : ∀ σ, r σ = if good σ then u else v)
    (h : cost < ∑ σ, 1 / d * r σ) :
    ∃ a : F, a - b ∈ sampleShift q R T ∧ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ a‖ ≤ (2 : ℝ) ^ r σ := by
  have lift (z : F) (hz : z ∈ shiftIdeal q T) : z ∈ sampleShift q R T := by
    intro M hm
    have hn : (2 : F) ^ q ≠ 0 := pow_ne_zero _ (by norm_num)
    refine ⟨z / 2 ^ q, ?_, by field_simp⟩
    intro j
    obtain ⟨y, hy⟩ := (mem_shiftIdeal q T z).mp hz j
    rw [div_mul_eq_mul_div, hy, mul_div_cancel_left₀ _ hn]
    exact incl M hm y
  by_cases ht : ∃ j, T j ≠ 0
  · have hn : shiftFraction q T ht ≠ 0 := by
      intro he
      apply shiftIdeal_ne_bot q T
      ext z
      change z ∈ shiftFraction q T ht ↔ z ∈ (⊥ : Submodule (𝓞 F) F)
      rw [he]
      simp
    have hs (σ : F →ₐ[ℚ] ℂ) : r (conjEmbedding σ) = r σ := by
      rw [hr, hr]
      simp only [stable]
    rw [hd] at h
    obtain ⟨a, ha, hb⟩ := cover _ hn b r hs ((hcost ht).trans h.le)
    exact ⟨a, lift _ ha, hb⟩
  · push Not at ht
    refine ⟨0, lift _ ?_, fun σ => ?_⟩
    · exact (mem_shiftIdeal q T _).mpr fun j => ⟨0, by simp [ht j]⟩
    · rw [map_zero, norm_zero]
      positivity

end
end Q484.Readout

