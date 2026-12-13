import HistoryCompose
import HistoryExtension

namespace E949.Restriction.Padding
open E949.Ranked
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α] {X Y Z : State α}
    {f : X.data.coord → Y.data.coord}
    {send : (X.data.coord → ℚ) → (Y.data.coord → ℚ)}

/-- Precompose the two branches of the first copy with the original embedding.
Once this step is made, both histories use literally the same target. -/
theorem Extension.first_move (e : Extension X Y f send) (good : Good X)
    (move : Move Y Z) : Move X Z := by
  obtain ⟨l,r,left,right,hl,hr,bl,br,eq,kind⟩ := move
  have sub : Set.MapsTo f X.live Y.live := by
    intro i hi
    rw [e.live]
    exact ⟨i,hi,rfl⟩
  refine ⟨l ∘ f,r ∘ f,left ∘ send,right ∘ send,e.labels.compose hl,
    e.labels.compose hr,e.branch.compose bl e.injective sub,
    e.branch.compose br e.injective sub,?_,?_⟩
  · rw [eq,e.live,Set.image_image,Set.image_image]
    <;> rfl
  rcases kind with ⟨table,spec⟩|⟨p,j,U,danger,priv,table,spec⟩
  · refine Or.inl ⟨table.precomp e.injective sub,?_⟩
    rw [spec,e.spec,Set.image_image,Set.image_image]
    <;> rfl
  · obtain ⟨i,rfl,cp,cu,d⟩ := e.pull_danger good danger
    refine Or.inr ⟨pull f p,i,pull f '' U,d,⟨e.every i,priv.2⟩,?_,?_⟩
    · have he : (left ∘ send) '' (pull f '' U) = left '' U := by
        have imageEq := congrArg (fun T => left '' T) cu
        change left '' (send '' (pull f '' U)) = left '' U at imageEq
        rw [Set.image_image] at imageEq
        exact imageEq
      rw [he]
      exact table.precomp e.injective sub
    · rw [spec,e.spec,Set.image_image,Set.image_image]
      simp only [Function.comp_apply, cp]

theorem Extension.condition (e : Extension X Y f send)
    (old : Condition Move Good X) : Condition Move Good Y := by
  refine (condition_iff (a := Y) (step := Move) (good := Good)).mpr ?_
  exact ⟨e.promote old.initial, fun _ move => old.next (e.first_move old.initial move)⟩

/-- Add arbitrary unused coordinates in a new finite ambient space. The source
has no inactive coordinates, and the embedding preserves only its table. -/
theorem add_fresh_coordinates (e : Extension X Y f send)
    (old : Condition Move Good X) :
    Condition Move Good (⟨Y.data,Set.univ⟩ : State α) :=
  add_unused Y.data (Set.subset_univ Y.live) e.saved (e.condition old)

#print axioms Extension.first_move
#print axioms add_fresh_coordinates
end E949.Restriction.Padding

