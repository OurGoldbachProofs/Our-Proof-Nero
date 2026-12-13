import HistoryInherit
namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical
variable {α : Type} [LinearOrder α] [OrderBot α]
  {I X Y : Frame α} {src : X.coord → I.coord} {fold : Y.coord → X.coord}
  {side : I.coord → Option Bool}


theorem fork_create (L R : Embedding X Y fold)
    {p j U} (T : CopyTable Set.univ L.f R.f Y.ht Y.pair Y.closure True
      (rank Y.ht Y.pair (active (L.send '' U))))
    (ne : L.f j ≠ R.f j) (m : Mixed (side ∘ src) p)
    (orig : ∃ e : Embedding I X src, LiftedDanger I X e.f e.send p j U)
    {w : Y.coord → ℚ} (sign : w = L.send p + R.send p ∨ w = -(L.send p + R.send p)) :
    Fork I Y (src ∘ fold) side w := by
  obtain ⟨e,i,ei,ep,eu,d⟩ := orig
  have em : Mixed side (pull e.f p) := by
    apply (mixed_relabel e.labels e.origin side _).mp
    rwa [ep]
  refine ⟨e.comp L,e.comp R,_,_,_,d,em,?_,?_,?_,?_,?_⟩
  · change L.f (e.f i) ≠ R.f (e.f i)
    rwa [ei]
  · intro a ha
    apply T.low trivial (e.f a) (Set.mem_univ _)
    have h := (e.comp L).not_below _ _ ha
    rw [← (e.comp L).labels.active_image] at h
    change Y.ht (L.f (e.f a)) ≤ rank Y.ht Y.pair
      (active ((L.send ∘ e.send) '' (pull e.f '' U))) at h
    have eq : (L.send ∘ e.send) '' (pull e.f '' U) = L.send '' U := by
      calc
        _ = L.send '' (e.send '' (pull e.f '' U)) := by
          ext z
          constructor
          · rintro ⟨x,hx,rfl⟩
            exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
          · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
            exact ⟨x,hx,rfl⟩
        _ = _ := by rw [eu]
    rwa [eq] at h
  · intro a
    exact T.same trivial (e.f a) (Set.mem_univ _)
  · intro a k neq
    have pet : e.f a ∈ petal Set.univ L.f R.f := ⟨Set.mem_univ _,neq⟩
    have bound := (T.cross _ pet _ pet (e.f k) (Set.mem_univ _) (Or.inl trivial)).1
    exact bound.trans (ranked_pair_le Y.ht Y.pair _ _ neq)
  · change w = L.send (e.send (pull e.f p)) + R.send (e.send (pull e.f p)) ∨
      w = -(L.send (e.send (pull e.f p)) + R.send (e.send (pull e.f p)))
    rwa [ep]

theorem HasOrigins.weak (old : HasOrigins I X src side) (L R : Embedding X Y fold)
    (spec : Y.spectrum = L.send '' X.spectrum ∪ R.send '' X.spectrum) :
    HasOrigins I Y (src ∘ fold) side := by
  intro w hw m
  rw [spec] at hw
  rcases hw with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
  · exact old.inherit_point L ht m
  · exact old.inherit_point R ht m

theorem HasOrigins.strong (old : HasOrigins I X src side) (L R : Embedding X Y fold)
    {p j U} (T : CopyTable Set.univ L.f R.f Y.ht Y.pair Y.closure True
      (rank Y.ht Y.pair (active (L.send '' U))))
    (ne : L.f j ≠ R.f j)
    (orig : Mixed (side ∘ src) p →
      ∃ e : Embedding I X src, LiftedDanger I X e.f e.send p j U)
    (mixed : Mixed (side ∘ (src ∘ fold)) (L.send p + R.send p) ↔ Mixed (side ∘ src) p)
    (spec : Y.spectrum = (L.send '' X.spectrum ∪ R.send '' X.spectrum) ∪
      {L.send p + R.send p, -(L.send p + R.send p)}) :
    HasOrigins I Y (src ∘ fold) side := by
  intro w hw m
  rw [spec] at hw
  rcases hw with (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)|h
  · exact old.inherit_point L ht m
  · exact old.inherit_point R ht m
  have sign : w = L.send p + R.send p ∨ w = -(L.send p + R.send p) := h
  have mp : Mixed (side ∘ src) p := by
    apply mixed.mp
    rcases sign with rfl|rfl
    · exact m
    · exact (mixed_opposite _ _).mp m
  exact Or.inr (fork_create L R T ne mp (orig mp) sign)

#print axioms HasOrigins.strong
end E949.History

