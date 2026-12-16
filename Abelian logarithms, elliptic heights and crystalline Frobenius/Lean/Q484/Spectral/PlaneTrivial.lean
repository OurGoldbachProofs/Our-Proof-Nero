import Q484.Spectral.SystemIncidence
import Q484.Spectral.IncidentProduct

namespace Q484.Spectral
open scoped Classical

variable {S T : Type} [Fintype S] [Fintype T]

private theorem planeValueInstances (G : OrdinarySystem (S ⊕ T))
    {B : S ⊕ T → Type} {F F' : ∀ i, Fintype (B i)} {V : (∀ i, B i) → ℂ} :
    @OrdinarySystem.value _ _ G B F V = @OrdinarySystem.value _ _ G B F' V := by
  rw [Subsingleton.elim F F']

theorem OrdinarySystem.placed_inl (G : OrdinarySystem (S ⊕ T))
    (D : S ⊕ T → Type) [∀ i, Fintype (D i)] [∀ t : T, Unique (D (.inr t))]
    (V : (∀ i : S, D (.inl i)) → ℂ) :
    G.placed Sum.inl (fun i : S => D (.inl i)) V =
      G.value D (fun x => V (fun i => x (.inl i))) := by
  let B := incidenceBasis (Sum.inl : S → S ⊕ T) (fun i => D (.inl i))
  let inst : ∀ i, Fintype (B i) := by unfold B; infer_instance
  let read : ∀ i, B i → D i
    | .inl s, z => z ⟨s,rfl⟩
    | .inr _, _ => default
  let write : ∀ i, D i → B i := fun _ z j => cast (congrArg D j.property.symm) z
  unfold OrdinarySystem.placed
  refine Eq.trans (planeValueInstances G (F' := inst)) ?_
  apply le_antisymm
  · exact G.pullback_le (D := B) (E := D) read (fun x => V (fun i => x (.inl i)))
  · exact G.pullback_le (D := D) (E := B) write
      (incidenceTensor Sum.inl (fun i : S => D (.inl i)) V)

end Q484.Spectral
