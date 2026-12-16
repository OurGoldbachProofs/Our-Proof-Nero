import Q473Plus.Exact.LogImage

namespace Q473Plus.Exact

variable {R V I J : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem actionGeneratorSpan (f : I → Module.End R V) (v : J → V)
    (P : Module.End R V) :
    (actionLattice (Submodule.span R (Set.range f))
      (Submodule.span R (Set.range v))).map P =
      Submodule.span R (Set.range fun t : I × J => P (f t.1 (v t.2))) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap,actionLatticeGenerated]
    intro i x hx
    let T := Submodule.span R (Set.range fun t : I × J => P (f t.1 (v t.2)))
    have h : Submodule.span R (Set.range v) ≤ T.comap (P.comp (f i)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span ⟨(i,j),rfl⟩
    exact h hx
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,(actionLatticeGenerated f _ _).mp le_rfl i (v j)
      (Submodule.subset_span ⟨j,rfl⟩),rfl⟩

end Q473Plus.Exact
