import Mathlib

namespace Q484.Spectral
open scoped Classical

variable {S ι J : Type} [Fintype J] {D : S → Type}
    (e : ι ≃ (∀ i, D i)) (support : J → Set S) (anchor : ∀ j, ↥(support j))
    (A : J → Type) [∀ j, Fintype (A j)]
    (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Y : ι → ℝ)

/-- Each choice of one symbol per edge gives an entry equal to one. -/
theorem sharedProduct_entry_one
    (hY : ∀ x, (Y x : ℂ) = ∏ j, if ∀ i (h : i ∈ support j),
        read i (e x i) j h =
          read (anchor j).val (e x (anchor j).val) j (anchor j).property
      then 1 else 0) (a : ∀ j, A j) :
    Y (e.symm (fun i => (read i).symm (fun j _ => a j))) = 1 := by
  apply Complex.ofReal_injective
  rw [hY, Complex.ofReal_one]
  refine Finset.prod_eq_one fun j _ => ite_eq_left ?_
  intro i hi
  simp only [Equiv.apply_symm_apply]

theorem sharedProduct_nonzero (ha : ∀ j, 0 < Fintype.card (A j))
    (hY : ∀ x, (Y x : ℂ) = ∏ j, if ∀ i (h : i ∈ support j),
        read i (e x i) j h =
          read (anchor j).val (e x (anchor j).val) j (anchor j).property
      then 1 else 0) : Y ≠ 0 := by
  let a : ∀ j, A j := fun j => Classical.choice (Fintype.card_pos_iff.mp (ha j))
  have h := sharedProduct_entry_one e support anchor A read Y hY a
  intro hz
  rw [hz, Pi.zero_apply] at h
  exact zero_ne_one h

end Q484.Spectral
