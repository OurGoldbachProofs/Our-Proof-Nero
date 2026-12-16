import Q484.Criterion.EntryLabels
import Q484.Smooth.RankFactor

namespace Q484.Criterion

variable {I A T : Type} [Fintype I] {ρ digits : ℕ} {B C : ℝ}

theorem entryRange_of_bound {z : ℂ} (hz : ‖z‖ ≤ C)
    (hB : C + 2 / (2 : ℝ)^digits ≤ B) (hd : C ≤ 2^digits) :
    EntryRange digits B z :=
  ⟨(add_le_add hz le_rfl).trans hB, hz.trans hd⟩

theorem entryFactors (M : Matrix I I ℂ) (hr : M.rank ≤ ρ)
    (hm : ∀ i j, ‖M i j‖ ≤ C)
    (hC : 1 ≤ C) (hB : C + 2 / (2 : ℝ)^digits ≤ B) (hd : C ≤ 2^digits) :
    ∃ (P : Matrix I (Fin ρ) ℂ) (Q : Matrix (Fin ρ) I ℂ),
      P * Q = M ∧ (∀ i k, EntryRange digits B (P i k)) ∧
      ∀ k j, EntryRange digits B (Q k j) := by
  obtain ⟨P,Q,he,hp,hq⟩ := Q484.Smooth.boundedRankFactor M hr hm
  exact ⟨P,Q,he,fun i k => entryRange_of_bound ((hp i k).trans hC) hB hd,
    fun k j => entryRange_of_bound (hq k j) hB hd⟩

/-- StationGoal uses the same factors for every word visiting a fixed
station and letter. The choice is made before specifying that word. -/
theorem stationEntryFactors (M : A → T → ℕ → Fin 2 → Matrix I I ℂ)
    (hr : ∀ a k j b, (M a k j b).rank ≤ ρ)
    (hm : ∀ a k j b i l, ‖M a k j b i l‖ ≤ C)
    (hC : 1 ≤ C) (hB : C + 2 / (2 : ℝ)^digits ≤ B) (hd : C ≤ 2^digits) :
    ∃ (P : A → T → ℕ → Fin 2 → Matrix I (Fin ρ) ℂ)
      (Q : A → T → ℕ → Fin 2 → Matrix (Fin ρ) I ℂ),
      (∀ a k j b, P a k j b * Q a k j b = M a k j b) ∧
      (∀ a k j b i l, EntryRange digits B (P a k j b i l)) ∧
      (∀ a k j b i l, EntryRange digits B (Q a k j b i l)) := by
  choose P Q he hp hq using fun a k j b =>
    entryFactors (M a k j b) (hr a k j b) (hm a k j b) hC hB hd
  exact ⟨P,Q,he,hp,hq⟩

end Q484.Criterion
