import Mathlib

namespace Q473Plus.Volume

variable {J I : Type} [Fintype J]

def cutSupport (x : J → ℤ) : ℤ := ∑ j, |x j|

theorem cutSupport_subadditive (x y : J → ℤ) :
    cutSupport (x + y) ≤ cutSupport x + cutSupport y := by
  unfold cutSupport
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun j _ => abs_add_le (x j) (y j))

/-- On each cone where the support function is linear, each cutting
coordinate has constant weak sign on the generating rays. -/
theorem cutSupport_sign (v : I → J → ℤ)
    (linear : ∀ i k, cutSupport (v i + v k) = cutSupport (v i) + cutSupport (v k))
    (j : J) : (∀ i, 0 ≤ v i j) ∨ (∀ i, v i j ≤ 0) := by
  by_contra! h
  obtain ⟨⟨i, hi⟩, ⟨k, hk⟩⟩ := h
  have he := linear i k
  unfold cutSupport at he
  rw [← Finset.sum_add_distrib] at he
  refine (ne_of_lt ?_) he
  apply Finset.sum_lt_sum (fun l _ => abs_add_le (v i l) (v k l))
  refine ⟨j, Finset.mem_univ _, ?_⟩
  change |v i j + v k j| < |v i j| + |v k j|
  rw [abs_of_neg hi, abs_of_pos hk, abs_lt]
  constructor <;> omega

end Q473Plus.Volume
