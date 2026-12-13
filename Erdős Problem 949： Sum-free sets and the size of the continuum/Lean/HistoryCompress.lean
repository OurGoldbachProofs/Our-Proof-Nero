import HistoryFactor

namespace E949.Restriction.Padding
open E949.Ranked
open scoped Classical
variable {α : Type} [LinearOrder α] [OrderBot α] {X T Y : State α}
    {f : T.data.coord → Y.data.coord}
    {send : (T.data.coord → ℚ) → (Y.data.coord → ℚ)}

theorem cancel_image {A B : Type} {u : A → B} (inj : Function.Injective u)
    {S V : Set A} (h : u '' S = u '' V) : S = V := by
  ext x
  constructor
  · intro hx
    have h' : u x ∈ u '' V := h ▸ (show u x ∈ u '' S from ⟨x,hx,rfl⟩)
    obtain ⟨z,hz,eq⟩ := h'
    exact inj eq ▸ hz
  · intro hx
    have h' : u x ∈ u '' S := h.symm ▸ (show u x ∈ u '' V from ⟨x,hx,rfl⟩)
    obtain ⟨z,hz,eq⟩ := h'
    exact inj eq ▸ hz

theorem Extension.compress_move (e : Extension T Y f send)
    (he : ∀ i, Y.data.ht (f i) = T.data.ht i)
    (pe : ∀ i j, Y.data.pair (f i) (f j) = T.data.pair i j)
    (full : X.live = Set.univ) (move : Move X Y) : Move X T := by
  obtain ⟨l,r,left,right,hl,hr,bl,br,eq,kind⟩ := move
  obtain ⟨a,A,rfl,rfl,hA⟩ := e.factor full hl
    (show l '' X.live ⊆ Y.live by rw [eq]; exact Set.subset_union_left)
  obtain ⟨b,B,rfl,rfl,hB⟩ := e.factor full hr
    (show r '' X.live ⊆ Y.live by rw [eq]; exact Set.subset_union_right)
  have inj : Set.InjOn (f ∘ a) X.live ∧ Set.InjOn (f ∘ b) X.live := by
    rcases kind with ⟨table,_⟩ | ⟨_,_,_,_,_,table,_⟩ <;> exact ⟨table.left,table.right⟩
  refine ⟨a,b,A,B,hA,hB,e.reflect_branch inj.1 bl,e.reflect_branch inj.2 br,?_,?_⟩
  · apply cancel_image e.injective
    rw [← e.live,eq,Set.image_union,Set.image_image,Set.image_image]
    <;> rfl
  rcases kind with ⟨table,spec⟩|⟨p,j,U,danger,priv,table,spec⟩
  · refine Or.inl ⟨e.reflect_table he pe table (fun h => False.elim h),?_⟩
    apply cancel_image e.labels.injective
    rw [← e.spec,spec,Set.image_union,Set.image_image,Set.image_image]
    <;> rfl
  · refine Or.inr ⟨p,j,U,danger,⟨priv.1,fun h => priv.2 (congrArg f h)⟩,?_,?_⟩
    · apply e.reflect_table he pe table
      intro _ i hi
      have rule := e.branch.comparison i (e.every i)
        (active (A '' U)) (fun k _ => e.every k)
      rw [← e.labels.active_image, Set.image_image] at rule
      exact le_of_not_gt (fun bad => (not_lt_of_ge hi) (rule.mpr bad))
    · apply cancel_image e.labels.injective
      rw [← e.spec, spec]
      simp only [Set.image_union, Set.image_image, Set.image_insert_eq, Set.image_singleton,
        e.labels.neg, e.labels.add, Function.comp_apply, Function.comp_def]

#print axioms Extension.compress_move
end E949.Restriction.Padding
