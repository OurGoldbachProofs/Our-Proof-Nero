import Q473Plus.Exact.Split

namespace Q473Plus.Exact

variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def actionLattice (M : Submodule R (Module.End R V)) (L : Submodule R V) :
    Submodule R V := ⨆ x : M, L.map x.val

theorem actionLatticeGenerated (f : I → Module.End R V) (L T : Submodule R V) :
    actionLattice (Submodule.span R (Set.range f)) L ≤ T ↔
      ∀ i x, x ∈ L → f i x ∈ T := by
  rw [actionLattice,iSup_le_iff]
  constructor
  · intro h i x hx
    exact h ⟨f i,Submodule.subset_span ⟨i,rfl⟩⟩ ⟨x,hx,rfl⟩
  · rintro h m _ ⟨x,hx,rfl⟩
    let ev : Module.End R V →ₗ[R] V :=
      { toFun := fun a => a x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have mem : Submodule.span R (Set.range f) ≤ T.comap ev := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact h i x hx
    exact mem m.property

theorem differencesEqLogImage (a : I → Module.End R V) (H : Set I) (L : Submodule R V)
    (log : H → Module.End R V) (u : H → Module.End R V)
    (unit : ∀ i, L.map (u i) = L)
    (factor : ∀ i x, x ∈ L → log i x = a i.val (u i x) - u i x) :
    differencesOn a L H = actionLattice (Submodule.span R (Set.range log)) L := by
  apply le_antisymm
  · apply (differencesOn_le a L _ H).mpr
    intro i hi x hx
    have h : x ∈ L.map (u ⟨i,hi⟩) := by rw [unit]; exact hx
    obtain ⟨y,hy,rfl⟩ := h
    exact (factor ⟨i,hi⟩ y hy) ▸
      (actionLatticeGenerated log L _).mp le_rfl ⟨i,hi⟩ y hy
  · apply (actionLatticeGenerated log L _).mpr
    intro i x hx
    rw [factor i x hx]
    have mem : u i x ∈ L.map (u i) := ⟨x,hx,rfl⟩
    rw [unit] at mem
    exact (differencesOn_le a L _ H).mp le_rfl i.val i.property _ mem

end Q473Plus.Exact

