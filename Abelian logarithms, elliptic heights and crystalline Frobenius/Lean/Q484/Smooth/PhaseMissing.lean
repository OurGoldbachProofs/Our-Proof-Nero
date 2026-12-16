import Mathlib

namespace Q484.Smooth

theorem phase_missing {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Finset (Finset (Fin k))) (q : ↥S → V) (h : Finset.univ ∈ S) :
    ∃ g : Fin k → (Fin k → ℂ) → V,
      (∀ i, ∀ y z : Fin k → ℂ, (∀ j, j ≠ i → y j = z j) → g i y = g i z) ∧
      ∀ x : Fin k → ℂ, (∑ c : ↥S, (∏ j ∈ c.val, x j) • q c) =
        (∏ j, x j) • q ⟨Finset.univ, h⟩ + ∑ i, g i x := by
  classical
  let full : ↥S := ⟨Finset.univ, h⟩
  let rest := (Finset.univ : Finset ↥S).erase full
  have missing (c : ↥rest) : ∃ i, i ∉ c.val.val := by
    by_contra! hall
    have he : c.val = full := Subtype.ext (Finset.eq_univ_of_forall hall)
    exact (Finset.mem_erase.mp c.property).1 he
  choose slot hslot using missing
  let term := fun (c : ↥S) (x : Fin k → ℂ) => (∏ j ∈ c.val, x j) • q c
  let g := fun (i : Fin k) (x : Fin k → ℂ) =>
    ∑ c : ↥rest, if slot c = i then term c.val x else 0
  refine ⟨g, ?_, ?_⟩
  · intro i y z hy
    unfold g
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases he : slot c = i
    · simp only [if_pos he]
      have hp : (∏ j ∈ c.val.val, y j) = ∏ j ∈ c.val.val, z j := by
        refine Finset.prod_congr rfl fun j hj => hy j ?_
        intro hj'
        exact hslot c (by rw [he, ← hj']; exact hj)
      unfold term
      rw [hp]
    · simp [he]
  · intro x
    have hr : (∑ i, g i x) = ∑ c ∈ rest, term c x := by
      unfold g
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact Finset.sum_attach rest (fun c => term c x)
    rw [hr]
    exact (Finset.add_sum_erase Finset.univ (fun c => term c x)
      (Finset.mem_univ full)).symm

end Q484.Smooth
