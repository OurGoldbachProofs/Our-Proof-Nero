import Q484.Compression.MarkedBlock

namespace Q484.Compression
open scoped Kronecker

variable {Y D T α : Type*}

def cosetPreserving (M : Matrix (Y × (D × T)) (Y × (D × T)) ℂ) : Prop :=
  ∀ x y, x.2.1 ≠ y.2.1 → M x y = 0

theorem coset_shift (Y D : Type*) [DecidableEq Y] [DecidableEq D] (Z : Matrix T T ℂ) :
    cosetPreserving ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix D D ℂ) ⊗ₖ Z)) := by
  intro x y h
  change (1 : Matrix Y Y ℂ) x.1 y.1 *
    ((1 : Matrix D D ℂ) x.2.1 y.2.1 * Z x.2.2 y.2.2) = 0
  simp [Matrix.one_apply, h]

theorem coset_marked [DecidableEq D] [DecidableEq T] (B : Matrix Y Y ℂ) (p : D × T) :
    cosetPreserving (markedBlock B p) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  have hij : i ≠ j := by
    intro e
    subst j
    exact h rfl
  simp only [markedBlock_apply, ite_eq_right hij]

theorem coset_weighted_sum (s : Finset α) (w : α → ℂ)
    (M : α → Matrix (Y × (D × T)) (Y × (D × T)) ℂ)
    (h : ∀ p, cosetPreserving (M p)) :
    cosetPreserving (∑ p ∈ s, w p • M p) := by
  intro x y hxy
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun p _ => by rw [Matrix.smul_apply, h p x y hxy, smul_zero]

end Q484.Compression
