import HistoryCode

namespace E949.Syntax949
variable {n m : ℕ} {S : Set (Space n)}

theorem Generated.linear (s : Generated S) (L : Space n →ₗ[ℚ] Space m) :
    Generated (L '' S) := by
  have eq : affine (n := n) (m := m) (L,0) = L := by
    funext x
    exact add_zero _
  have h := s.image (m := m) (L,0)
  rwa [eq] at h

theorem of_finite (s : S.Finite) : Generated S := by
  classical
  simpa using finite s.toFinset
end E949.Syntax949

namespace E949.Restriction

open E949.Syntax949
variable {ι κ : Type} {f : ι → κ} {send : (ι → ℚ) → (κ → ℚ)}

theorem Relabels.smul (h : Relabels f send) (c : ℚ) (x) :
    send (c • x) = c • send x := by
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    simp only [Pi.smul_apply,h.1]
  · simp only [Pi.smul_apply,h.2 _ j hj, smul_zero]

def Relabels.linear (h : Relabels f send) : (ι → ℚ) →ₗ[ℚ] (κ → ℚ) where
  toFun := send
  map_add' := h.add
  map_smul' := h.smul

def pullLinear (a : ι → κ) : (κ → ℚ) →ₗ[ℚ] (ι → ℚ) where
  toFun := pull a
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

namespace Padding
variable {α : Type} [LinearOrder α] [OrderBot α]
    {X Y : Frame α} {m : ℕ}

theorem HasSyntax.linear_image (syn : HasSyntax X)
    (L : (X.coord → ℚ) →ₗ[ℚ] (Y.coord → ℚ)) (b : Fin m ≃ Y.coord) :
    Generated (pull b '' (L '' X.spectrum)) := by
  obtain ⟨n,a,s⟩ := syn
  let F := (pullLinear b).comp (L.comp (pullLinear a.symm))
  have eq : F '' (pull a '' X.spectrum) = pull b '' (L '' X.spectrum) := by
    have retract : ∀ x : X.coord → ℚ, pull a.symm (pull a x) = x := by
      intro x
      funext i
      exact congrArg x (a.apply_symm_apply i)
    ext y
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,by
        change pull b (L x) = pull b (L (pull a.symm (pull a x)))
        rw [retract]⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,by
        change pull b (L (pull a.symm (pull a x))) = pull b (L x)
        rw [retract]⟩
  rw [← eq]
  exact s.linear F

theorem HasSyntax.any_order (syn : HasSyntax X) (b : Fin m ≃ X.coord) :
    Generated (pull b '' X.spectrum) := by
  have h := syn.linear_image (Y := X) LinearMap.id b
  change Generated (pull b '' (id '' X.spectrum)) at h
  rwa [Set.image_id] at h

theorem move_syntax {S T : State α} (syn : HasSyntax S.data) (move : Move S T) :
    HasSyntax T.data := by
  obtain ⟨l,r,left,right,hl,hr,_,_,_,kind⟩ := move
  let b := (Fintype.equivFin T.data.coord).symm
  have old := (syn.linear_image (Y := T.data) hl.linear b).union
    (syn.linear_image (Y := T.data) hr.linear b)
  refine ⟨_,b,?_⟩
  rcases kind with ⟨_,spec⟩ | ⟨p,_,_,_,_,_,spec⟩
  · rw [spec, Set.image_union]
    exact old
  · rw [spec, Set.image_union, Set.image_union]
    apply old.union
    apply of_finite
    exact ((Set.finite_singleton _).insert _).image _

theorem history_syntax {S T : State α} (syn : HasSyntax S.data)
    (path : Relation.ReflTransGen Move S T) : HasSyntax T.data := by
  induction path with
  | refl => exact syn
  | tail _ move ih => exact move_syntax ih move

#print axioms HasSyntax.any_order
#print axioms history_syntax
end Padding
end E949.Restriction

