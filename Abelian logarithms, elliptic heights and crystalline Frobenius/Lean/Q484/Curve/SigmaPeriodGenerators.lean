import Mathlib

namespace Q484.Curve
noncomputable section
variable {d : ℕ} (b : Fin (2*d) → Fin d → ℂ)

def sigmaPeriodPoints (i : Fin (2*d)) : Submodule.span ℚ (Set.range b) :=
  ⟨b i, Submodule.subset_span ⟨i,rfl⟩⟩

def sigmaPeriodLattice : AddSubgroup (Submodule.span ℚ (Set.range b)) :=
  AddSubgroup.closure (Set.range (sigmaPeriodPoints b))

theorem sigmaPeriodSpan :
    Submodule.span ℚ (sigmaPeriodLattice b : Set (Submodule.span ℚ (Set.range b))) = ⊤ := by
  have hb : Submodule.span ℚ (Set.range (sigmaPeriodPoints b)) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff (Submodule.span ℚ (Set.range b))
      (s := b) (fun i => Submodule.subset_span ⟨i,rfl⟩)).mpr rfl
  exact top_unique (hb ▸ (show Submodule.span ℚ (Set.range (sigmaPeriodPoints b)) ≤
    Submodule.span ℚ (sigmaPeriodLattice b : Set (Submodule.span ℚ (Set.range b))) from
      Submodule.span_mono AddSubgroup.subset_closure))

theorem sigmaPeriodImage :
    (sigmaPeriodLattice b).map (Submodule.span ℚ (Set.range b)).subtype.toAddMonoidHom =
      AddSubgroup.closure (Set.range b) := by
  rw [sigmaPeriodLattice, AddMonoidHom.map_closure, ← Set.range_comp]
  rfl

theorem sigmaPeriodPreserve (f : Module.End ℂ (Fin d → ℂ))
    (hf : ∀ x ∈ sigmaPeriodLattice b, ∃ y ∈ sigmaPeriodLattice b,
      f ((Submodule.span ℚ (Set.range b)).subtype x) =
        (Submodule.span ℚ (Set.range b)).subtype y) :
    ∀ x ∈ AddSubgroup.closure (Set.range b), f x ∈ AddSubgroup.closure (Set.range b) := by
  rw [← sigmaPeriodImage b]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he⟩ := hf x hx
  exact ⟨y,hy,he.symm⟩

end
end Q484.Curve
