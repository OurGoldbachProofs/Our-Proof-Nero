import Mathlib

namespace Q484.Curve

theorem arc_transcendental {F R L : Type*} [Field F] [IsAlgClosed F] [CommRing R]
    [Field L] [Algebra F R] [Algebra F L]
    (x : R →ₐ[F] L) (h : ¬ ∃ e : R →ₐ[F] F, ∀ a, x a = algebraMap F L (e a)) :
    ∃ t, Transcendental F (x t) := by
  classical
  by_contra hn
  have vals (t : R) : ∃ c : F, algebraMap F L c = x t := by
    have hz : IsAlgebraic F (x t) := by
      by_contra ht
      exact hn ⟨t, ht⟩
    let E := IntermediateField.adjoin F ({x t} : Set L)
    let : Algebra.IsAlgebraic F E := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
    have hm : x t ∈ E := IntermediateField.subset_adjoin F _ (Set.mem_singleton (x t))
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic E] at hm
    exact hm
  choose e he using vals
  have hi := (algebraMap F L).injective
  let g : R →ₐ[F] F :=
    { toFun := e
      map_zero' := by apply hi; simp only [he, map_zero]
      map_one' := by apply hi; simp only [he, map_one]
      map_add' := by intro a b; apply hi; simp only [he, map_add]
      map_mul' := by intro a b; apply hi; simp only [he, map_mul]
      commutes' := by
        intro a
        apply hi
        change algebraMap F L (e (algebraMap F R a)) = algebraMap F L a
        rw [he, x.commutes] }
  exact h ⟨g, fun a => (he a).symm⟩

end Q484.Curve
