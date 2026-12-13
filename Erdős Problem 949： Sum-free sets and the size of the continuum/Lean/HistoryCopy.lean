import HistoryGraph

namespace E949.History

variable {ι ν σ α : Type*} [LinearOrder α]

/-- A common branch can be selected if all three pairs of positions can be
    put together. Root coordinates may occur in either copy. -/
theorem choose_branch (a b k : Option Bool) (hab : together a b)
    (hak : together a k) (hbk : together b k) :
    ∃ s : Bool, together a (some s) ∧ together b (some s) ∧ together k (some s) := by
  unfold together at *
  cases a with
  | some i => exact ⟨i, by grind⟩
  | none =>
    cases b with
    | some i => exact ⟨i, by grind⟩
    | none =>
      cases k with
      | some i => exact ⟨i, by grind⟩
      | none => exact ⟨false, by grind⟩

/-- Derive the transfer obligation from branchwise comparison preservation.
    For operation II the opposite copy of k has precisely the same height. -/
theorem copy_comparison
    (fold : ν → ι) (side : ν → Option Bool) (strong : Prop)
    (height : ν → α) (rank : ν → ν → α)
    (before : ι → ι → ι → Prop)
    (branchwise : ∀ s : Bool, ∀ a b k, together (side a) (some s) →
      together (side b) (some s) → together (side k) (some s) →
      rank a b < height k → before (fold a) (fold b) (fold k))
    (twin : strong → ∀ s : Bool, ∀ k, ∃ k', together (side k') (some s) ∧
      fold k' = fold k ∧ height k' = height k)
    (a b k : ν) (h : rank a b < height k)
    (ab : together (side a) (side b))
    (ak : strong ∨ together (side a) (side k))
    (bk : strong ∨ together (side b) (side k)) :
    before (fold a) (fold b) (fold k) := by
  by_cases hs : strong
  · obtain ⟨s,ha,hb,_⟩ := choose_branch (side a) (side b) none ab
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    obtain ⟨k',hk,fe,he⟩ := twin hs s k
    rw [← fe]
    exact branchwise s a b k' ha hb hk (by rwa [he])
  · obtain ⟨s,ha,hb,hk⟩ :=
      choose_branch _ _ _ ab (ak.resolve_left hs) (bk.resolve_left hs)
    exact branchwise s a b k ha hb hk h

/-- Old points use one side. The added opposite pair uses both sides and
    folds into the support of its centre. -/
theorem copied_cliques (edge : ι → ι → Prop) (fold : ν → ι)
    (side : ν → Option Bool) (strong : Prop)
    (left right : (ι → ℚ) → (ν → ℚ))
    (leftSide : ∀ x a, left x a ≠ 0 → together (side a) (some false) ∧ x (fold a) ≠ 0)
    (rightSide : ∀ x a, right x a ≠ 0 → together (side a) (some true) ∧ x (fold a) ≠ 0)
    (S centres : Set (ι → ℚ))
    (old : ∀ t ∈ S, ∀ a b, t a ≠ 0 → t b ≠ 0 → edge a b)
    (new : ∀ t ∈ centres, strong ∧ ∀ a b, t a ≠ 0 → t b ≠ 0 → edge a b)
    (v : ν → ℚ)
    (member : v ∈ left '' S ∨ v ∈ right '' S ∨
      ∃ p ∈ centres, v = left p + right p ∨ v = -(left p + right p)) :
    ∀ a b, v a ≠ 0 → v b ≠ 0 →
      edge (fold a) (fold b) ∧ (strong ∨ together (side a) (side b)) := by
  rcases member with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩|⟨p,hp,sign⟩
  · intro a b ha hb
    obtain ⟨sa,fa⟩ := leftSide x a ha
    obtain ⟨sb,fb⟩ := leftSide x b hb
    refine ⟨old x hx _ _ fa fb, Or.inr ?_⟩
    unfold together at *
    grind
  · intro a b ha hb
    obtain ⟨sa,fa⟩ := rightSide x a ha
    obtain ⟨sb,fb⟩ := rightSide x b hb
    refine ⟨old x hx _ _ fa fb, Or.inr ?_⟩
    unfold together at *
    grind
  · have support : ∀ a, v a ≠ 0 → p (fold a) ≠ 0 := by
      intro a ha he
      have hl : left p a = 0 := by
        by_contra hn
        exact (leftSide _ _ hn).2 he
      have hr : right p a = 0 := by
        by_contra hn
        exact (rightSide _ _ hn).2 he
      apply ha
      rcases sign with rfl|rfl <;> simp [hl,hr]
    intro a b ha hb
    exact ⟨(new p hp).2 _ _ (support a ha) (support b hb), Or.inl (new p hp).1⟩

#print axioms copy_comparison
#print axioms copied_cliques
end E949.History
