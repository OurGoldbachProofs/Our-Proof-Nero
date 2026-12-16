import Q484.Compression.Selections

namespace Q484.Compression

noncomputable section
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

def fullDirectionChoice (q : ↥(fullSelectionIndices α β)) (a : α) : β :=
  Classical.choose (((mem_fullSelections_iff _).mp
    ((mem_fullSelectionIndices _).mp q.property)).2 a)

theorem fullDirectionChoice_graph (q : ↥(fullSelectionIndices α β)) :
    selectionGraph (fullDirectionChoice q) = q.val.val := by
  apply Eq.symm
  apply selectionGraph_maximal _ ((mem_allSelections _).mp q.val.property)
  rintro ⟨a,b⟩ hb
  rw [← (mem_selectionGraph _ _ _).mp hb]
  exact Classical.choose_spec (((mem_fullSelections_iff _).mp
    ((mem_fullSelectionIndices _).mp q.property)).2 a)

open scoped Classical in
def fullDirectionMatrix (β : Type*) [Fintype β] (h : (α → γ) → ℂ) :
    Matrix ↥(fullSelectionIndices α (β × γ)) (α → β) ℂ :=
  Matrix.of fun q f => if f = (fun a => (fullDirectionChoice q a).1)
    then h (fun a => (fullDirectionChoice q a).2) else 0

theorem fullDirectionMatrix_mulVec [DecidableEq α] (h : (α → γ) → ℂ)
    (x : (α → β) → ℂ) (q : ↥(fullSelectionIndices α (β × γ))) :
    (fullDirectionMatrix β h).mulVec x q =
      h (fun a => (fullDirectionChoice q a).2) *
        x (fun a => (fullDirectionChoice q a).1) := by
  classical
  simp [Matrix.mulVec, dotProduct, fullDirectionMatrix, ite_mul]

theorem fullDirectionMatrix_bound (h : (α → γ) → ℂ) {B : ℝ}
    (hh : ∀ g, ‖h g‖ ≤ B) (q : ↥(fullSelectionIndices α (β × γ))) (f : α → β) :
    ‖fullDirectionMatrix β h q f‖ ≤ B := by
  classical
  simp only [fullDirectionMatrix, Matrix.of_apply]
  split
  · exact hh _
  · rw [norm_zero]
    exact (norm_nonneg _).trans (hh (fun a => (fullDirectionChoice q a).2))

end
end Q484.Compression
