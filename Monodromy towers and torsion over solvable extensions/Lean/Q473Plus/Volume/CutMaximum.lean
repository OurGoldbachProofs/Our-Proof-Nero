import Q473Plus.Volume.CutSupport

namespace Q473Plus.Volume

variable {J : Type} [Fintype J]

def signedCut (s : J → Bool) (x : J → ℤ) : ℤ :=
  ∑ j, if s j then x j else -x j

theorem signedCut_add (s : J → Bool) (x y : J → ℤ) :
    signedCut s (x + y) = signedCut s x + signedCut s y := by
  unfold signedCut
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.add_apply]
  split <;> abel

theorem cutSupport_maximum (x : J → ℤ) :
    (∀ s, signedCut s x ≤ cutSupport x) ∧ (∃ s, signedCut s x = cutSupport x) := by
  constructor
  · intro s
    apply Finset.sum_le_sum
    intro j _
    split
    · exact le_abs_self _
    · exact neg_le_abs _
  · refine ⟨fun j => decide (0 ≤ x j), ?_⟩
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : 0 ≤ x j
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (lt_of_not_ge h)]

theorem same_cut_chamber {s : J → Bool} {x y : J → ℤ}
    (hx : signedCut s x = cutSupport x) (hy : signedCut s y = cutSupport y) :
    cutSupport (x + y) = cutSupport x + cutSupport y := by
  apply le_antisymm (cutSupport_subadditive x y)
  rw [← hx, ← hy, ← signedCut_add]
  exact (cutSupport_maximum _).1 s

end Q473Plus.Volume
