import Q473Plus.Volume.Frames

namespace Q473Plus.Volume.Cartier

variable {I O : Type} [Fintype I] {R : I → Type} [∀ i, CommRing (R i)]
    [∀ i, Algebra ℂ (R i)] [∀ i, IsDomain (R i)]
    {T : O → Type} [∀ o, CommRing (T o)] [∀ o, Algebra ℂ (T o)]
    (left right : O → I) (F : ∀ o, R (left o) →ₐ[ℂ] T o)
    (G : ∀ o, R (right o) →ₐ[ℂ] T o) (a : ∀ o, (T o)ˣ)

/-- Extend each local denominator in a power of the chosen ample
bundle, then tensor the resulting global sections. -/
theorem common_denominator (den : ∀ i, R i)
    (extend : ∀ i, ∃ n : ℕ, ∃ s : frameSections left right F G (fun o => a o ^ n),
      den i ∣ s.val i ∧ ∀ j, s.val j ≠ 0) :
    ∃ n : ℕ, ∃ s : frameSections left right F G (fun o => a o ^ n),
      ∀ i, den i ∣ s.val i ∧ s.val i ≠ 0 := by
  classical
  choose n s h using extend
  refine ⟨∑ i, n i, ⟨fun j => ∏ i, (s i).val j, ?_⟩, ?_⟩
  · intro o
    rw [map_prod, map_prod]
    simp_rw [fun i => (s i).property o]
    rw [Finset.prod_mul_distrib]
    simp [Finset.prod_pow_eq_pow_sum]
  · intro i
    refine ⟨(h i).1.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)), ?_⟩
    exact Finset.prod_ne_zero_iff.mpr fun j _ => (h j).2 i

end Q473Plus.Volume.Cartier
