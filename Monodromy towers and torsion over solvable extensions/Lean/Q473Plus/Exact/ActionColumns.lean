import Q473Plus.Exact.LogImage
import Q473Plus.Exact.QuotientPresentation
namespace Q473Plus.Exact
open Module
variable {R I J N V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [Fintype N] [DecidableEq N]

theorem joint_action (a : I → Module.End R V) :
    differenceLattice a =
      actionLattice (Submodule.span R (Set.range fun i => a i - LinearMap.id)) ⊤ := by
  apply le_antisymm
  · rw [differenceLattice,iSup_le_iff]
    rintro i _ ⟨x,rfl⟩
    exact (actionLatticeGenerated (fun i => a i - LinearMap.id) ⊤ _).mp le_rfl i x trivial
  · apply (actionLatticeGenerated _ _ _).mpr
    intro i x _
    exact (le_iSup (fun j => LinearMap.range (a j - LinearMap.id)) i)
      (LinearMap.mem_range_self _ x)

theorem action_columns (f : J → Module.End R (N → R)) :
    actionLattice (Submodule.span R (Set.range f)) ⊤ =
      Submodule.span R (Set.range fun j : J × N => f j.1 (Pi.single j.2 1)) := by
  apply le_antisymm
  · apply (actionLatticeGenerated _ _ _).mpr
    intro i x _
    have eq : x = ∑ j : N, x j • Pi.single j (1 : R) := by
      funext k
      simp [Finset.sum_apply,Pi.single_apply]
    rw [eq,map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,j),rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact (actionLatticeGenerated f ⊤ _).mp le_rfl i (Pi.single j 1) trivial

theorem joint_columns {p : ℕ} [Fact p.Prime] (a : I → Module.End ℤ_[p] (N → ℤ_[p]))
    (f : J → Module.End ℤ_[p] (N → ℤ_[p]))
    (eq : Submodule.span ℤ_[p] (Set.range fun i => a i - LinearMap.id) =
      Submodule.span ℤ_[p] (Set.range f)) :
    (differenceLattice a).map integralInclusion =
      Submodule.span ℤ_[p] (Set.range fun j : J × N =>
        integralInclusion (f j.1 (Pi.single j.2 1))) := by
  rw [joint_action,eq,action_columns,Submodule.map_span,← Set.range_comp]
  rfl
end Q473Plus.Exact
