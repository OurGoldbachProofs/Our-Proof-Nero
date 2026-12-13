import HistoryThreshold

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical
noncomputable section

variable {α σ : Type} [LinearOrder α] [OrderBot α]

def full (X : Frame α) : State α := ⟨X,Set.univ⟩

def Valid (X : Frame α) (edge : X.coord → X.coord → Prop)
    (source : X.coord → σ) (allowed : σ → σ → σ → Prop) : Prop :=
  Threshold edge (low X.ht X.pair) source allowed ∧
    ∀ x ∈ X.spectrum, clique edge x

variable {X Y : Frame α} {edge : X.coord → X.coord → Prop}
  {source : X.coord → σ} {allowed : σ → σ → σ → Prop}

theorem valid_initial (X : Frame α) (allowed : X.coord → X.coord → X.coord → Prop)
    (ok : ∀ a b k, low X.ht X.pair a b k → allowed a b k) :
    Valid X (fun _ _ => True) id allowed :=
  ⟨fun a b k _ _ h => ⟨trivial,fun e => e,ok a b k h⟩, fun _ _ _ _ _ _ => trivial⟩

theorem Valid.danger (v : Valid X edge source allowed) (g : Good (full X))
    {p j U} (d : Danger X p j U) : clique edge p := by
  obtain ⟨hj,small,hu,_,hp,neg,_,x,y,a,b,hx,hy,hd⟩ := d
  exact (witness_graph X.ht X.pair g.2.2 g.1 g.2.1 hj small hu hp neg hx hy hd v.1 v.2).1

/-- Graph update attached to the actual embeddings of an admissible copy.
    The result records the source map, not just existence of a new graph. -/
theorem Valid.extend (v : Valid X edge source allowed)
    {l r : X.coord → Y.coord} {left right : (X.coord → ℚ) → (Y.coord → ℚ)}
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    {strong : Prop} {level : α}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure strong level)
    (D : Twin l r)
    (spec : ∀ w ∈ Y.spectrum, w ∈ left '' X.spectrum ∨ w ∈ right '' X.spectrum ∨
      ∃ p, (strong ∧ clique edge p) ∧ (w = left p + right p ∨ w = -(left p + right p))) :
    Valid Y (fun a b => edge (D.fold a) (D.fold b) ∧ (strong ∨ together (D.side a) (D.side b)))
      (source ∘ D.fold) allowed := by
  refine ⟨ranked_copy D T v.1 bl br, ?_⟩
  intro w hw
  apply copied_cliques edge D.fold D.side strong left right _ _ X.spectrum
    {p | strong ∧ clique edge p} v.2 (fun _ h => h) w (spec w hw)
  · intro x a h
    have ha : a ∈ Set.range l := by by_contra n; exact h (hl.2 x a n)
    obtain ⟨i,rfl⟩ := ha
    rw [hl.1] at h
    exact ⟨D.ls i, by rwa [D.left]⟩
  · intro x a h
    have ha : a ∈ Set.range r := by by_contra n; exact h (hr.2 x a n)
    obtain ⟨i,rfl⟩ := ha
    rw [hr.1] at h
    exact ⟨D.rs i, by rwa [D.right]⟩

theorem valid_after_step (v : Valid X edge source allowed)
    (g : Good (full X)) (m : Move (full X) (full Y)) :
    ∃ (nextEdge : Y.coord → Y.coord → Prop) (fold : Y.coord → X.coord),
      Valid Y nextEdge (source ∘ fold) allowed := by
  obtain ⟨l,r,left,right,hl,hr,bl,br,eq,kind⟩ := m
  have both : ∀ a : Y.coord, a ∈ Set.range l ∨ a ∈ Set.range r := by
    intro a
    change (Set.univ : Set Y.coord) = (l '' Set.univ) ∪ (r '' Set.univ) at eq
    have ha : a ∈ (Set.univ : Set Y.coord) := Set.mem_univ _
    rw [eq,Set.image_univ,Set.image_univ] at ha
    exact ha
  rcases kind with ⟨T,spec⟩|⟨p,j,U,d,_,T,spec⟩
  · obtain ⟨D⟩ := twin_exists T both
    refine ⟨_, D.fold, v.extend (Y := Y) hl hr bl br T D ?_⟩
    intro w hw
    change Y.spectrum = (left '' X.spectrum) ∪ (right '' X.spectrum) at spec
    rw [spec] at hw
    exact hw.imp_right Or.inl
  · obtain ⟨D⟩ := twin_exists T both
    refine ⟨_, D.fold, v.extend (Y := Y) hl hr bl br T D ?_⟩
    intro w hw
    change Y.spectrum = ((left '' X.spectrum) ∪ (right '' X.spectrum)) ∪
      {left p + right p, -(left p + right p)} at spec
    rw [spec] at hw
    rcases hw with (h|h)|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨p,⟨trivial,v.danger g d⟩,h⟩)

/-- Reachability requires goodness only before a step. The final graph can
    therefore be used to check the target of the last copy. -/
theorem valid_after (v : Valid X edge source allowed)
    (path : Relation.ReflTransGen (fun A B : Frame α => Good (full A) ∧ Move (full A) (full B)) X Y) :
    ∃ (nextEdge : Y.coord → Y.coord → Prop) (fold : Y.coord → X.coord),
      Valid Y nextEdge (source ∘ fold) allowed := by
  induction path with
  | refl => exact ⟨edge,id,v⟩
  | tail _ m ih =>
    obtain ⟨e,f,h⟩ := ih
    obtain ⟨e',f',h'⟩ := valid_after_step h m.1 m.2
    exact ⟨e',f ∘ f',h'⟩

#print axioms valid_after
end
end E949.History
