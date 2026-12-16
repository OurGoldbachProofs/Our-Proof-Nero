import Q484.Compression.DownsetCorner
import Q484.Compression.Selections

namespace Q484.Compression
open MvPolynomial

variable {α β : Type*} [Fintype α] [Fintype β]

theorem allSelections_down (α β : Type*) [Fintype α] [Fintype β] :
    ∀ c ∈ allSelections α β, ∀ q ⊆ c, q ∈ allSelections α β :=
  fun _ hc _ h => (mem_allSelections _).mpr (validSelection_mono h
    ((mem_allSelections _).mp hc))

variable [DecidableEq α] [DecidableEq β] (ρ : α × β → ℂ)

theorem selectionCorner_mul_neg :
    cornerDownMatrix (allSelections α β) ρ * cornerDownMatrix (allSelections α β) (-ρ) = 1 :=
  cornerDown_mul_neg _ ρ (allSelections_down α β)

theorem selectionCorner_neg_mul :
    cornerDownMatrix (allSelections α β) (-ρ) * cornerDownMatrix (allSelections α β) ρ = 1 :=
  cornerDown_neg_mul _ ρ (allSelections_down α β)

theorem selectionCorner_fixed (q : ↥(allSelections α β))
    (hq : q ∈ fullSelectionIndices α β) :
    linearFormSub (cornerDownMatrix (allSelections α β) ρ) q =
      MvPolynomial.X q :=
  cornerDown_fixed _ ρ q (fullSelectionIndices_maximal q hq)

theorem selectionCorner_fixed_row (q : ↥(allSelections α β))
    (hq : q ∈ fullSelectionIndices α β) (j : ↥(allSelections α β)) :
    cornerDownMatrix (allSelections α β) ρ q j = if q = j then 1 else 0 := by
  by_cases h : q = j
  · subst j
    simp [cornerDownMatrix, cornerWeight]
  · have hn : ¬ q.val ⊆ j.val := mt (fullSelectionIndices_maximal q hq j) (Ne.symm h)
    simp only [cornerDownMatrix, Matrix.of_apply, cornerWeight, hn, h, ↓reduceIte]

end Q484.Compression
