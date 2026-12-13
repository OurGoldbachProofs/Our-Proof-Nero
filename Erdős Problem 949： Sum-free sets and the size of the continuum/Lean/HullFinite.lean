import LemmaOne

namespace E949
variable {ι : Type} {D E : Set (ι → ℚ)} {x z t : ι → ℚ} {a : ℚ}

theorem Mix.enlarge_offsets (hz : Mix x D z a) (sub : D ⊆ E) : Mix x E z a := by
  induction hz with
  | point => exact Mix.point
  | offset h => exact Mix.offset (sub h)
  | pair _ _ ih ik => exact Mix.pair ih ik

theorem Mix.finite_offsets (hz : Mix x D z a) :
    ∃ U : Set (ι → ℚ), U ⊆ D ∧ U.Finite ∧ Mix x U z a := by
  induction hz with
  | point => exact ⟨∅,Set.empty_subset _,Set.finite_empty,Mix.point⟩
  | @offset u h =>
    exact ⟨{u},Set.singleton_subset_iff.mpr h,Set.finite_singleton u,
      Mix.offset (Set.mem_singleton u)⟩
  | pair _ _ ih ik =>
    obtain ⟨U,hU,fU,hu⟩ := ih
    obtain ⟨V,hV,fV,hv⟩ := ik
    exact ⟨U ∪ V,Set.union_subset hU hV,fU.union fV,
      Mix.pair (hu.enlarge_offsets Set.subset_union_left)
        (hv.enlarge_offsets Set.subset_union_right)⟩

theorem Mix.eq_point_of_empty (hz : Mix x D z a) (empty : ¬ D.Nonempty) : z = x := by
  induction hz with
  | point => rfl
  | offset h => exact (empty ⟨_,h⟩).elim
  | pair _ _ ih ik =>
    rw [ih,ik]
    funext i
    simp only [mid]
    ring

theorem dyHull_finite (hz : z ∈ dyHull (insert x D)) (ht : t ∈ dyHull (insert x D))
    (ne : z ≠ t) :
    ∃ U : Set (ι → ℚ), U ⊆ D ∧ U.Finite ∧ U.Nonempty ∧
      z ∈ dyHull (insert x U) ∧ t ∈ dyHull (insert x U) := by
  obtain ⟨_,mz⟩ := dyHull_mix.mp hz
  obtain ⟨_,mt⟩ := dyHull_mix.mp ht
  obtain ⟨U,hU,fU,hu⟩ := mz.finite_offsets
  obtain ⟨V,hV,fV,hv⟩ := mt.finite_offsets
  have zu := hu.enlarge_offsets (show U ⊆ U ∪ V from Set.subset_union_left)
  have tv := hv.enlarge_offsets (show V ⊆ U ∪ V from Set.subset_union_right)
  refine ⟨U ∪ V,Set.union_subset hU hV,fU.union fV,?_,
    dyHull_mix.mpr ⟨_,zu⟩,dyHull_mix.mpr ⟨_,tv⟩⟩
  by_contra empty
  exact ne ((zu.eq_point_of_empty empty).trans (tv.eq_point_of_empty empty).symm)

#print axioms dyHull_finite
end E949
