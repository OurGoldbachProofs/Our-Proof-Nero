import Mathlib

namespace Q484.Mixed

theorem exists_equal_norm_of_sum_eq_zero
    {I F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
    (s : Finset I) (x : I → F) (hs : s.Nonempty)
    (hsum : ∑ i ∈ s, x i = 0) (hx : ∀ i ∈ s, x i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ‖x i‖ = ‖x j‖ := by
  classical
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun j => ‖x j‖) hs
  refine ⟨i, hi, ?_⟩
  by_contra h
  have hsmall : ∀ j ∈ s.erase i, ‖x j‖ < ‖x i‖ := by
    intro j hj
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    exact lt_of_le_of_ne (hmax j hmem) fun he => h ⟨j, hmem, hne.symm, he.symm⟩
  have hbound : ∀ t : Finset I, (∀ j ∈ t, ‖x j‖ < ‖x i‖) →
      ‖∑ j ∈ t, x j‖ < ‖x i‖ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sum_empty, norm_zero]
      exact norm_pos_iff.mpr (hx i hi)
    | @insert a t ha ih =>
      intro ht
      rw [Finset.sum_insert ha]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt (ht a (Finset.mem_insert_self _ _))
          (ih fun j hj => ht j (Finset.mem_insert_of_mem hj)))
  have hlt := hbound (s.erase i) hsmall
  have he : ∑ j ∈ s.erase i, x j = -x i := by
    apply eq_neg_of_add_eq_zero_left
    rw [Finset.sum_erase_add _ _ hi, hsum]
  rw [he, norm_neg] at hlt
  exact (lt_irrefl _) hlt

end Q484.Mixed
