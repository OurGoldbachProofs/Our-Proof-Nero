import Q473Plus.Effect.RankMatch
namespace Q473Plus.Effect.Coleman
open Module Q473.Polar

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℚ V]

theorem lattice_span_rank (O : AddSubgroup V) [Module.Finite ℤ O] :
    finrank ℚ (Submodule.span ℚ (O : Set V)) = finrank ℤ O := by
  obtain ⟨e⟩ := finite_coords O rfl
  have : Module.Free ℤ O.toIntSubmodule :=
    Module.Free.of_basis ((Pi.basisFun ℤ _).map e.toIntLinearEquiv)
  have : Module.Finite ℤ O.toIntSubmodule := inferInstanceAs (Module.Finite ℤ O)
  exact Submodule.finrank_span_eq_finrank ℚ O.toIntSubmodule

def shortPair (L : AddSubgroup V) (S : Submodule ℚ V) :
    (L.prod L ⊓ (S.prod S).toAddSubgroup : AddSubgroup (V × V)) ≃+
      (L ⊓ S.toAddSubgroup : AddSubgroup V) × (L ⊓ S.toAddSubgroup : AddSubgroup V) where
  toFun x := (⟨x.val.1,x.property.1.1,x.property.2.1⟩,⟨x.val.2,x.property.1.2,x.property.2.2⟩)
  invFun y := ⟨(y.1.val,y.2.val),⟨y.1.property.1,y.2.property.1⟩,⟨y.1.property.2,y.2.property.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem pair_rank (L : AddSubgroup V) (r : ℝ)
    [Module.Finite ℤ (L ⊓ (shortSpan L r).toAddSubgroup : AddSubgroup V)] :
    finrank ℤ (L.prod L ⊓ ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup :
      AddSubgroup (V × V)) = 2 * finrank ℚ (shortSpan L r) := by
  let O := L ⊓ (shortSpan L r).toAddSubgroup
  have span : Submodule.span ℚ (O : Set V) = shortSpan L r := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · intro x hx
      exact hx.2
    exact Submodule.span_mono fun _ hx => ⟨hx.1,Submodule.subset_span hx⟩
  obtain ⟨e⟩ := finite_coords O rfl
  have : Module.Free ℤ O := Module.Free.of_basis ((Pi.basisFun ℤ _).map e.toIntLinearEquiv)
  have rank := lattice_span_rank O
  rw [span] at rank
  rw [(shortPair L (shortSpan L r)).toIntLinearEquiv.finrank_eq, Module.finrank_prod,
    two_mul, rank]

end Q473Plus.Effect.Coleman

