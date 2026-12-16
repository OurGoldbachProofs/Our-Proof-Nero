import Q473Plus.Surface.TrivialOpen

namespace Q473Plus.Surface
open Q473Plus.Exact Matrix
variable {p : ℕ} [Fact p.Prime]

theorem refine_open (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p])) [CompactSpace G]
    (W J : Subgroup G) (op : IsOpen (W : Set G)) (sq : ∀ x : W, ∃ y : W, y^2 = x)
    (inc : J ≤ W)
    (fin : (integralCoinvariants (J.map G.subtype) 0).toAddSubgroup.index ≠ 0) :
    ∃ V : Subgroup G, IsOpen (V : Set G) ∧ (∀ x : V, ∃ y : V, y^2 = x) ∧
      J ≤ V ∧ V ≤ W ∧ integralCoinvariants (V.map G.subtype) 0 =
        integralCoinvariants (J.map G.subtype) 0 := by
  let T := integralCoinvariants (J.map G.subtype) 0
  let V := W ⊓ (quotientTrivial T).comap G.subtype
  have vo : IsOpen (V : Set G) := op.inter ((quotientTrivial_open T fin).preimage continuous_subtype_val)
  have jv : J ≤ V := le_inf inc (Subgroup.map_le_iff_le_comap.mp
    ((quotientTrivial_iff _ T).mpr le_rfl))
  have vw : V ≤ W := inf_le_left
  refine ⟨V,vo,?_,jv,vw,le_antisymm ((quotientTrivial_iff _ _).mp
    (Subgroup.map_le_iff_le_comap.mpr inf_le_right)) ?_⟩
  · let U : OpenSubgroup G := ⟨W,op⟩
    letI : CompactSpace W := isCompact_iff_compactSpace.mp U.isClosed.isCompact
    let D : OpenSubgroup W := ⟨V.comap W.subtype,vo.preimage continuous_subtype_val⟩
    have : Finite (W ⧸ D.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ D.isOpen
    have : D.toSubgroup.FiniteIndex := D.finiteIndex_of_finite_quotient
    intro x
    obtain ⟨y,hy⟩ := sq ⟨x.val,vw x.property⟩
    have h : y ∈ D.toSubgroup := square_down sq D.toSubgroup y (by rw [hy]; exact x.property)
    refine ⟨⟨y.val,h⟩,?_⟩
    exact Subtype.ext (congrArg (fun z : W => z.val) hy)
  · apply (quotientTrivial_iff _ _).mp
    exact (Subgroup.map_mono jv).trans ((quotientTrivial_iff _ _).mpr le_rfl)

end Q473Plus.Surface
