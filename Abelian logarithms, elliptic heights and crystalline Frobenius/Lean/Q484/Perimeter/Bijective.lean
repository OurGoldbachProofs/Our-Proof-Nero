import Q484.Spectral.SubsetDiagonal

namespace Q484.Perimeter
open Q484.Spectral
open scoped Classical
noncomputable section

variable {S I : Type}

private def binaryFiber (f : I → S) (hf : Function.Bijective f) (s : S) :
    (s ∈ (Set.univ : Set S) → Fin 2) ≃
      incidenceBasis f (fun i => i ∈ (Set.univ : Set I) → Fin 2) s := by
  let j : {i // f i = s} := ⟨(hf.2 s).choose, (hf.2 s).choose_spec⟩
  refine ⟨fun x _ _ => x (Set.mem_univ s), fun y _ => y j (Set.mem_univ _), ?_, ?_⟩
  · intro x
    funext h
    rfl
  · intro y
    funext i
    have he : j = i := Subtype.ext (hf.1 (j.property.trans i.property.symm))
    subst i
    rfl

variable [Fintype S]

def binaryFull (P : OrdinarySystem S) : ℝ :=
  P.value (fun i => i ∈ (Set.univ : Set S) → Fin 2) (fullDiagonal Set.univ (Fin 2))

private theorem binaryValue_instances (P : OrdinarySystem S) (D : S → Type)
    (u v : ∀ s, Fintype (D s)) (T : (∀ s, D s) → ℂ) :
    @OrdinarySystem.value S _ P D u T = @OrdinarySystem.value S _ P D v T := by
  rw [Subsingleton.elim u v]

/-- Each fibre of a bijective placement has one leg, so the all-sites
binary diagonal is unchanged after placement. -/
theorem placed_binary_bijective [Fintype I] (P : OrdinarySystem S) (f : I → S)
    (hf : Function.Bijective f) :
    P.placed f (fun i => i ∈ (Set.univ : Set I) → Fin 2) (fullDiagonal Set.univ (Fin 2)) =
      binaryFull P := by
  have he := P.relabel (D := fun j => j ∈ (Set.univ : Set S) → Fin 2)
    (E := incidenceBasis f (fun i => i ∈ (Set.univ : Set I) → Fin 2))
    (binaryFiber f hf)
    (incidenceTensor f (fun i => i ∈ (Set.univ : Set I) → Fin 2)
      (fullDiagonal Set.univ (Fin 2)))
  symm
  refine Eq.trans ?_ (he.trans (by unfold OrdinarySystem.placed; exact binaryValue_instances P _ _ _ _))
  unfold binaryFull
  apply congrArg (P.value (fun j => j ∈ (Set.univ : Set S) → Fin 2))
  funext z
  change fullDiagonal Set.univ (Fin 2) z =
    fullDiagonal (Set.univ : Set I) (Fin 2) (fun i _ => z (f i) (Set.mem_univ _))
  have h : (∃ a : Fin 2, ∀ j (hj : j ∈ (Set.univ : Set S)), z j hj = a) ↔
      (∃ a : Fin 2, ∀ i : I, ∀ _ : i ∈ (Set.univ : Set I), z (f i) (Set.mem_univ _) = a) := by
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,fun i _ => ha (f i) (Set.mem_univ _)⟩
    · rintro ⟨a,ha⟩
      refine ⟨a,?_⟩
      intro j hj
      obtain ⟨i,rfl⟩ := hf.2 j
      exact ha i (Set.mem_univ _)
  unfold fullDiagonal
  split
  · rename_i hleft
    exact (ite_eq_left (h.mp hleft)).symm
  · rename_i hleft
    exact (ite_eq_right (mt h.mpr hleft)).symm

end
end Q484.Perimeter

