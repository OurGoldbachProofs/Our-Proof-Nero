import Q484.Stopping.ActualIndex

namespace Q484.Stopping
open Q484.Main

theorem basis_image_closure {κ ι : Type} [Fintype ι] (L : Submodule ℤ (κ → ℤ))
    (b : Module.Basis ι ℤ L) (N : ℕ) :
    L.toAddSubgroup.map (reduceIntegral N) =
      AddSubgroup.closure (Set.range fun j => reduceIntegral N (b j : κ → ℤ)) := by
  classical
  apply le_antisymm
  · rintro v ⟨u,hu,rfl⟩
    let x : L := ⟨u,hu⟩
    have he : (∑ j, b.repr x j • (b j : κ → ℤ)) = u := by
      have hs := congrArg L.subtype (b.sum_repr x)
      rw [map_sum] at hs
      refine Eq.trans (Finset.sum_congr rfl ?_) hs
      intro j _
      exact (map_smul L.subtype (b.repr x j) (b j)).symm
    rw [← he, map_sum]
    apply AddSubgroup.sum_mem
    intro j _
    rw [map_zsmul]
    apply AddSubgroup.zsmul_mem
    apply AddSubgroup.subset_closure
    exact ⟨j,rfl⟩
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨j,rfl⟩
    exact ⟨_,(b j).property,rfl⟩

theorem integralSolutions_image {κ ι : Type} [Fintype κ] [Fintype ι]
    (F : Set (κ → ℤ)) (b : Module.Basis ι ℤ (integralSolutions F)) (N : ℕ) :
    (integralSolutions F).toAddSubgroup.map (reduceIntegral N) =
      AddSubgroup.closure (Set.range fun j => reduceIntegral N (b j : κ → ℤ)) :=
  basis_image_closure _ b N

end Q484.Stopping
