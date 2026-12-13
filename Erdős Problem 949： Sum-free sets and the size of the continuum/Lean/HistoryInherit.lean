import HistoryOrigin
import HistoryPure
namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical
variable {α : Type} [LinearOrder α] [OrderBot α]
  {I X Y : Frame α} {src : X.coord → I.coord} {fold : Y.coord → X.coord}
  {side : I.coord → Option Bool}


theorem origins_initial (I : Frame α) (side : I.coord → Option Bool) :
    HasOrigins I I id side :=
  fun w hw m => Or.inl ⟨Embedding.ident I,w,hw,m,rfl⟩

theorem located_initial (I : Frame α) (side : I.coord → Option Bool) :
    Located I I id side :=
  fun _ _ _ d _ _ _ _ _ _ _ _ => ⟨Embedding.ident I,Embedding.ident_danger d⟩

theorem Embedding.not_below (g : Embedding X Y fold)
    (i : X.coord) (A : Finset X.coord)
    (h : X.ht i ≤ rank X.ht X.pair A) :
    Y.ht (g.f i) ≤ rank Y.ht Y.pair (A.image g.f) :=
  le_of_not_gt (fun high => (not_lt_of_ge h)
    ((g.branch.comparison i (Set.mem_univ _) A (fun _ _ => Set.mem_univ _)).mpr high))

theorem MixedOrigin.inherit_point {w : X.coord → ℚ}
    (proof : MixedOrigin I X src side w) (g : Embedding X Y fold) :
    MixedOrigin I Y (src ∘ fold) side (g.send w) := by
  rcases proof with ⟨e,t,ht,m,rfl⟩|⟨e,f,p,j,U,d,m,ne,lo,same,bound,sign⟩
  · exact Or.inl ⟨e.comp g,t,ht,m,rfl⟩
  right
  refine ⟨e.comp g,f.comp g,p,j,U,d,m,fun he => ne (g.inj he),?_,?_,?_,?_⟩
  · intro i hi
    exact congrArg g.f (lo i hi)
  · intro i
    have order := g.branch.order
    exact le_antisymm
      ((order _ (Set.mem_univ _) _ (Set.mem_univ _)).mp (same i).le)
      ((order _ (Set.mem_univ _) _ (Set.mem_univ _)).mp (same i).symm.le)
  · intro i k neq
    have old := bound i k (fun he => neq (congrArg g.f he))
    have h := g.not_below _ _ old
    rw [Finset.image_insert,Finset.image_singleton] at h
    exact h
  · rcases sign with rfl|rfl
    · exact Or.inl (g.labels.add _ _)
    · exact Or.inr ((g.labels.neg _).trans (congrArg Neg.neg (g.labels.add _ _)))

theorem mixed_of_sent (g : Embedding X Y fold)
    {v : X.coord → ℚ} (m : Mixed (side ∘ (src ∘ fold)) (g.send v)) :
    Mixed (side ∘ src) v := by
  have each : ∀ b, (∃ i, (side ∘ (src ∘ fold)) i = some b ∧ g.send v i ≠ 0) →
      ∃ i, (side ∘ src) i = some b ∧ v i ≠ 0 := by
    rintro b ⟨i,hi,h⟩
    have mem : i ∈ Set.range g.f := by by_contra n; exact h (g.labels.2 _ _ n)
    obtain ⟨j,rfl⟩ := mem
    simp only [Function.comp_apply,g.origin] at hi
    exact ⟨j,hi,by rwa [g.labels.1] at h⟩
  exact ⟨each _ m.1,each _ m.2⟩

theorem HasOrigins.inherit_point (old : HasOrigins I X src side) (g : Embedding X Y fold)
    {v : X.coord → ℚ} (hv : v ∈ X.spectrum)
    (m : Mixed (side ∘ (src ∘ fold)) (g.send v)) :
    MixedOrigin I Y (src ∘ fold) side (g.send v) :=
  (old v hv (mixed_of_sent g m)).inherit_point g

#print axioms MixedOrigin.inherit_point
#print axioms HasOrigins.inherit_point
end E949.History
