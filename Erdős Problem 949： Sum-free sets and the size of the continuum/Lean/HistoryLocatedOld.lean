import HistoryOrigin
import HistoryEmbeddingDanger

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α]
    {I X Y : Frame α} {src : X.coord → I.coord} {fold : Y.coord → X.coord}
    {side : I.coord → Option Bool}

theorem Embedding.pull_mixed {kind : X.coord → Option Bool}
    (L : Embedding X Y fold) {w : Y.coord → ℚ} (supp : Supported (Set.range L.f) w)
    (mix : Mixed (kind ∘ fold) w) : Mixed kind (pull L.f w) := by
  have descend : ∀ b, (∃ i, (kind ∘ fold) i = some b ∧ w i ≠ 0) →
      ∃ i, kind i = some b ∧ pull L.f w i ≠ 0 := by
    rintro b ⟨i,hi,hne⟩
    have mem : i ∈ Set.range L.f := by by_contra h; exact hne (supp i h)
    obtain ⟨k,rfl⟩ := mem
    exact ⟨k,by simpa only [Function.comp_apply,L.origin] using hi,hne⟩
  exact ⟨descend false mix.1,descend true mix.2⟩

theorem Located.old (loc : Located I X src side) (L : Embedding X Y fold)
    {p j U x y a b}
    (h : LiftedDanger X Y L.f L.send p j U)
    (hx : Mix p U x a) (hy : Mix p U y b) (hd : x-y ∈ Y.spectrum)
    (mix : ∃ w ∈ tests p U (x-y), Mixed (side ∘ (src ∘ fold)) w) :
    ∃ e : Embedding I Y (src ∘ fold), LiftedDanger I Y e.f e.send p j U := by
  obtain ⟨i,hi,cp,cu,d⟩ := h
  have hp : Supported (Set.range L.f) p := by
    intro k hk
    exact (congrFun cp k).symm.trans (L.labels.2 _ _ hk)
  have hu : Carried (Set.range L.f) U := by
    intro u hmem
    rw [← cu] at hmem
    obtain ⟨v,_,rfl⟩ := hmem
    exact L.labels.2 v
  have diffSupp : Supported (Set.range L.f) (x-y) := by
    intro k hk
    rw [Pi.sub_apply,Embedding.mix_supported hx hp hu k hk,
      Embedding.mix_supported hy hp hu k hk,sub_zero]
  have oldDiff : pull L.f x - pull L.f y ∈ X.spectrum := by
    apply (L.exactSpec _).mp
    change L.send (pull L.f (x-y)) ∈ Y.spectrum
    rwa [L.labels.restore diffSupp]
  have oldMix : ∃ w ∈ tests (pull L.f p) (pull L.f '' U) (pull L.f x - pull L.f y),
      Mixed (side ∘ src) w := by
    obtain ⟨w,hw,m⟩ := mix
    rcases hw with rfl|⟨u,hmem,rfl⟩
    · exact ⟨_,Or.inl rfl,L.pull_mixed (kind := side ∘ src) diffSupp m⟩
    · have support : Supported (Set.range L.f) (p+u) := by
        intro k hk
        rw [Pi.add_apply,hp k hk,hu u hmem k hk,add_zero]
      exact ⟨pull L.f (p+u),Or.inr ⟨pull L.f u,⟨u,hmem,rfl⟩,rfl⟩,
        L.pull_mixed (kind := side ∘ src) support m⟩
  obtain ⟨e,back⟩ := loc _ _ _ d _ _ _ _ (pull_mix L.f hx) (pull_mix L.f hy) oldDiff oldMix
  refine ⟨e.comp L,e.comp_danger L ⟨i,hi,cp,cu,d⟩ ?_⟩
  have eq : fold j = i := (congrArg fold hi.symm).trans (L.origin i)
  rw [eq]
  exact back

#print axioms Located.old
end E949.History
