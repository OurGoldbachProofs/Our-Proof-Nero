import Q484.Spectral.FullDiagonal
import Q484.Spectral.SystemIncidence

namespace Q484.Spectral
open scoped Classical
noncomputable section

variable {S : Type}

private def subsetDiagonalFibers (I : Set S) (D : Type) (j : S) :
    (j ∈ I → D) ≃ incidenceBasis (fun i : ↥I => i.val)
      (fun i => i ∈ (Set.univ : Set ↥I) → D) j where
  toFun x i _ := x (show j ∈ I by rw [← i.property]; exact i.val.property)
  invFun y hj := y ⟨⟨j,hj⟩,rfl⟩ (Set.mem_univ _)
  left_inv _ := rfl
  right_inv y := by
    funext i h
    rcases i with ⟨⟨k,hk⟩,rfl⟩
    rfl

private theorem subsetDiagonalValue [Fintype S] (G : OrdinarySystem S) (D : S → Type)
    (f g : ∀ s, Fintype (D s)) (T : (∀ s, D s) → ℂ) :
    @OrdinarySystem.value S _ G D f T = @OrdinarySystem.value S _ G D g T := by
  rw [Subsingleton.elim f g]

theorem subsetDiagonal [Fintype S] (G : OrdinarySystem S) (I : Set S) [Fintype ↥I]
    (D : Type) [Fintype D] :
    G.value (fun i => i ∈ I → D) (fullDiagonal I D) =
      G.placed (fun i : ↥I => i.val) (fun i => i ∈ (Set.univ : Set ↥I) → D)
        (fullDiagonal Set.univ D) := by
  have he := G.relabel (D := fun j => j ∈ I → D)
    (E := incidenceBasis (fun i : ↥I => i.val) (fun i => i ∈ (Set.univ : Set ↥I) → D))
    (subsetDiagonalFibers I D)
    (incidenceTensor (fun i : ↥I => i.val) (fun i => i ∈ (Set.univ : Set ↥I) → D)
      (fullDiagonal Set.univ D))
  refine Eq.trans ?_ (he.trans (by unfold OrdinarySystem.placed; exact subsetDiagonalValue G _ _ _ _))
  apply congrArg (G.value (fun j => j ∈ I → D))
  funext z
  change fullDiagonal I D z =
    fullDiagonal (Set.univ : Set ↥I) D (fun i _ => z i.val i.property)
  have h : (∃ a : D, ∀ j (hj : j ∈ I), z j hj = a) ↔
      (∃ a : D, ∀ i : ↥I, ∀ _ : i ∈ (Set.univ : Set ↥I), z i.val i.property = a) := by
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,fun i _ => ha i.val i.property⟩
    · rintro ⟨a,ha⟩
      exact ⟨a,fun j hj => ha ⟨j,hj⟩ (Set.mem_univ _)⟩
  unfold fullDiagonal
  split
  · rename_i hleft
    exact (ite_eq_left (h.mp hleft)).symm
  · rename_i hleft
    exact (ite_eq_right (mt h.mpr hleft)).symm

end
end Q484.Spectral

