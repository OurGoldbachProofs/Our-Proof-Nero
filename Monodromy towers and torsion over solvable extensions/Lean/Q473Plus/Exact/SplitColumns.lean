import Q473Plus.Exact.ActionColumns
open Module
namespace Q473Plus.Exact
variable {R I J N V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [Fintype N] [DecidableEq N]

theorem full_differences (a : I → Module.End R V) :
    differenceLattice a = differencesOn a ⊤ Set.univ := by
  apply le_antisymm
  · rw [differenceLattice,iSup_le_iff]
    rintro i _ ⟨x,rfl⟩
    exact (differencesOn_le a ⊤ _ Set.univ).mp le_rfl i trivial x trivial
  · refine (differencesOn_le a ⊤ _ Set.univ).mpr ?_
    intro i _ x _
    exact (le_iSup (fun j => LinearMap.range (a j - LinearMap.id)) i)
      (LinearMap.mem_range_self _ x)

theorem projected_columns (f : J → Module.End R (N → R)) (P : Module.End R (N → R)) :
    actionLattice (Submodule.span R (Set.range f)) (Submodule.map P ⊤) =
      Submodule.span R (Set.range fun j : J × N => f j.1 (P (Pi.single j.2 1))) := by
  refine Eq.trans ?_ (action_columns (fun j => (f j).comp P))
  apply le_antisymm
  · refine (actionLatticeGenerated _ _ _).mpr ?_
    rintro i _ ⟨x,hx,rfl⟩
    exact (actionLatticeGenerated (fun j => (f j).comp P) ⊤ _).mp le_rfl i x hx
  · refine (actionLatticeGenerated _ _ _).mpr ?_
    intro i x hx
    exact (actionLatticeGenerated f (Submodule.map P ⊤) _).mp le_rfl i _ ⟨x,hx,rfl⟩

theorem split_columns {K : Type*} (a : I → Module.End R (N → R))
    (C : Set I) (P : Module.End R (N → R))
    (comm : ∀ i x, P (a i x) = a i (P x))
    (bound : ∀ i x, (a i x - x) - P (a i x - x) ∈ differencesOn a ⊤ C)
    (fixed : K → N → R) (fixedEq : differencesOn a ⊤ C = Submodule.span R (Set.range fixed))
    (log u : ↥(Set.univ : Set I) → Module.End R (N → R))
    (unit : ∀ i, (Submodule.map P ⊤).map (u i) = Submodule.map P ⊤)
    (factor : ∀ i x, x ∈ Submodule.map P ⊤ → log i x = a i.val (u i x) - u i x)
    (f : J → Module.End R (N → R))
    (gen : Submodule.span R (Set.range log) = Submodule.span R (Set.range f)) :
    differenceLattice a = Submodule.span R (Set.range (Sum.elim fixed
      (fun j : J × N => f j.1 (P (Pi.single j.2 1))))) := by
  rw [full_differences,splitDifferences a ⊤ _ C (Set.subset_univ _) P
    (fun i _ => comm i) (fun i _ x _ => bound i x),
    differencesEqLogImage a _ _ log u unit factor,gen,projected_columns,fixedEq,
    ← Submodule.span_union,Set.Sum.elim_range]
end Q473Plus.Exact
