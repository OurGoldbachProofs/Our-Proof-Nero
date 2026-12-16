import Q484.Spectral.SweepExpansion
import Q484.Spectral.SweepSelection

namespace Q484.Spectral
open Finset
open scoped Classical

theorem sweepTailRegroup {n : ℕ} {B : Type*} [AddCommMonoid B]
    (l : ℝ) (f : Finset (Fin n) → B) :
    (∑ j ∈ (range (n+1)).filter (fun j : ℕ => l*n < (j : ℝ)),
       ∑ e ∈ powersetCard j (univ : Finset (Fin n)), f e) =
    ∑ e ∈ (univ : Finset (Fin n)).powerset.filter
      (fun e => ¬ (e.card : ℝ) ≤ l*n), f e := by
  have hf (j : ℕ) : powersetCard j (univ : Finset (Fin n)) =
      (univ : Finset (Fin n)).powerset.filter (fun e => e.card = j) := by
    ext e
    simp only [mem_powersetCard, mem_filter, mem_powerset]
  have hs (j : ℕ) : (∑ e ∈ powersetCard j (univ : Finset (Fin n)), f e) =
      ∑ e ∈ (univ : Finset (Fin n)).powerset, if e.card = j then f e else 0 := by
    rw [hf, sum_filter]
  simp_rw [hs]
  rw [Finset.sum_comm, Finset.sum_filter (s := (univ : Finset (Fin n)).powerset)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have he : e.card ≤ n := by simpa using e.card_le_univ
  by_cases h : l*n < (e.card : ℝ)
  · rw [Finset.sum_eq_single_of_mem e.card (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)]
    · simp [not_le,h]
    · intro j _ hj
      simp [Ne.symm hj]
  · rw [if_neg (not_not.mpr (le_of_not_gt h))]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : e.card ≠ j := by
      intro heq
      exact h (heq.symm ▸ (mem_filter.mp hj).2)
    simp [hne]
theorem sweepETail_regroup {n : ℕ} (l : ℝ) (E Z G : Fin n → ℝ) :
    sweepETail l E Z G =
    ∑ j ∈ (range (n+1)).filter (fun j : ℕ => l*n < (j : ℝ)),
      ∑ e ∈ powersetCard j (univ : Finset (Fin n)),
        (∏ i ∈ e, E i) * ∏ i ∈ eᶜ, (Z i + G i) :=
  (sweepTailRegroup l (fun e => (∏ i ∈ e, E i) * ∏ i ∈ eᶜ, (Z i + G i))).symm

end Q484.Spectral


