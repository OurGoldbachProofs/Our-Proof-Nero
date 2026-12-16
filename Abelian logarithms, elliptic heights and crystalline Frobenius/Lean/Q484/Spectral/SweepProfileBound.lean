import Q484.Spectral.SweepProfile
import Q484.Spectral.SweepPatternBound

namespace Q484.Spectral
open Finset Real
open scoped Classical

variable {C I : Type} [Fintype C] [Fintype I] [Nonempty C] [Nonempty I]

theorem sweepProfileBound (w : C → I → Fin 3) (W : C → Finset (I → Fin 3))
    (cell : C → ℝ) (l u R M A L : ℝ)
    (hl : (∑ c, ((sweepMultiplicity w c 1).val : ℝ)) ≤
      l * (Fintype.card I * Fintype.card C : ℝ))
    (hu : (∑ c, ((sweepMultiplicity w c 2).val : ℝ)) ≤
      u * (Fintype.card I * Fintype.card C : ℝ))
    (hmem : ∀ c, w c ∈ W c)
    (hprofile : ∀ c, ∀ z ∈ W c, ∀ j : Fin 3,
      (univ.filter fun i => z i = j).card = (sweepMultiplicity w c j).val)
    (hR : 0 < R) (hM : 0 ≤ M) (ha : 0 ≤ A) (hL : 0 ≤ L)
    (selector : ∀ c, cell c ≤ ((Fintype.card I - correctionCount (w c) : ℕ) : ℝ) * M +
      (correctionCount (w c) : ℝ) * A + L * (log ((W c).card : ℝ) / log 2)) :
    let m := (∑ c, sweepFraction (sweepMultiplicity w) c) / Fintype.card C
    m ∈ Set.Icc (0:ℝ) 1 ∧ m ≤ l+u ∧
    ∑ c, cell c / R ≤ ((Fintype.card C : ℝ) * Fintype.card I / R) *
      (M + (l+u)*A + L*patternEntropy m) := by
  intro m
  have hr : m ≤ l+u := sweepProfileAverage {w} l u
    (by simpa using hl) (by simpa using hu) (sweepMultiplicity w)
    (mem_image_of_mem _ (mem_singleton_self _))
  have hp : (0 : ℝ) < Fintype.card C := by positivity
  have hm : m ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (sum_nonneg fun c _ => (sweepFraction_spec w c).1.1) hp.le,
      (div_le_iff₀ hp).mpr ?_⟩
    exact (sum_le_sum (s := univ) (fun c _ => (sweepFraction_spec w c).1.2)).trans_eq
      (by simp)
  refine ⟨hm, hr, sweepPatternBound W (fun c => correctionCount (w c))
    (sweepFraction (sweepMultiplicity w)) cell m l u R M A L
    (fun c => ⟨w c, hmem c⟩) (fun _ => card_le_univ _) ?_
    (fun c => (sweepFraction_spec w c).1) (fun c => (sweepFraction_spec w c).2)
    hm (mul_div_cancel₀ _ hp.ne').symm hr hR hM ha hL selector⟩
  intro c z hz
  rw [sweepProfileCorrections w c, ← hprofile c z hz 1, ← hprofile c z hz 2]
  exact sweepProfileCorrections (fun _ : C => z) c

end Q484.Spectral
