import RankTrigger

namespace E949.Ranked
noncomputable section
variable {R W α : Type}

/-- The root, the first petal and the second petal are disjoint coordinate
blocks. We use the product for algebra and the sum for coordinate ranks. -/
def join : ((R → ℚ) × (W → ℚ) × (W → ℚ)) ≃+ ((R ⊕ (W ⊕ W)) → ℚ) where
  toFun x := Sum.elim x.1 (Sum.elim x.2.1 x.2.2)
  invFun f := (fun i => f (.inl i), fun i => f (.inr (.inl i)), fun i => f (.inr (.inr i)))
  left_inv := by intro x; rfl
  right_inv := by intro f; funext i; rcases i with i | (j|j) <;> rfl
  map_add' := by intro x y; funext i; rcases i with i | (j|j) <;> rfl

@[simp] theorem join_root (x : (R → ℚ) × (W → ℚ) × (W → ℚ)) (i : R) :
    join x (.inl i) = x.1 i := rfl

@[simp] theorem join_left (x : (R → ℚ) × (W → ℚ) × (W → ℚ)) (i : W) :
    join x (.inr (.inl i)) = x.2.1 i := rfl

@[simp] theorem join_right (x : (R → ℚ) × (W → ℚ) × (W → ℚ)) (i : W) :
    join x (.inr (.inr i)) = x.2.2 i := rfl

variable [Fintype R] [Fintype W] [LinearOrder α] [OrderBot α]
    (ht : (R ⊕ (W ⊕ W)) → α)
    (pairRank : (R ⊕ (W ⊕ W)) → (R ⊕ (W ⊕ W)) → α)

def joined (x y : (R → ℚ) × (W → ℚ) × (W → ℚ)) : Prop :=
  trigger ht pairRank (join x) (join y)

theorem old_cross
    (bound : ∀ (i k : W) (j : R), ht (.inl j) ≤ pairRank (.inr (.inl i)) (.inr (.inr k)))
    (a : R → ℚ) (b : W → ℚ) (c : R → ℚ) (d : W → ℚ)
    (hb : b ≠ 0) (hd : d ≠ 0) : ¬ joined ht pairRank (a,b,0) (c,0,d) := by
  obtain ⟨i,hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra! h
    exact hb (funext h)
  obtain ⟨k,hk⟩ : ∃ k, d k ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  apply no_cross ht pairRank (join (a,b,0)) (join (c,0,d))
    (i := .inr (.inl i)) (k := .inr (.inr k)) (by simp) hi (Ne.symm hk)
  rintro (j|j|j) hj he
  · exact bound i k j
  · exact (hj he.symm).elim
  · exact (hj rfl).elim

theorem joined_private
    (bound : ∀ (i k : W) j, ht j ≤ pairRank (.inr (.inl i)) (.inr (.inr k)))
    (x y : (R → ℚ) × (W → ℚ) × (W → ℚ)) (h : joined ht pairRank x y) :
    x.2.1 = y.2.1 ∨ x.2.2 = y.2.2 := by
  by_contra! bad
  obtain ⟨i,hi⟩ : ∃ i, x.2.1 i ≠ y.2.1 i := by
    by_contra! he
    exact bad.1 (funext he)
  obtain ⟨k,hk⟩ : ∃ k, x.2.2 k ≠ y.2.2 k := by
    by_contra! he
    exact bad.2 (funext he)
  exact no_cross ht pairRank (join x) (join y)
    (i := .inr (.inl i)) (k := .inr (.inr k)) (by simp)
    hi hk (fun j _ _ => bound i k j) h

theorem joined_rule (S : Set ((R → ℚ) × (W → ℚ) × (W → ℚ))) :
    MidRule ht pairRank (join '' S) ↔ MidClosed (joined ht pairRank) S := by
  rw [trigger_rule]
  constructor
  · intro h x hx y hy hd
    obtain ⟨_,⟨z,hz,rfl⟩,he⟩ :=
      h (join x) ⟨x,hx,rfl⟩ (join y) ⟨y,hy,rfl⟩ hd
    exact ⟨z,hz,join.injective (by simpa only [map_add] using he)⟩
  · rintro h _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hd
    obtain ⟨z,hz,he⟩ := h x hx y hy hd
    exact ⟨join z,⟨z,hz,rfl⟩,by rw [← map_add,← map_add,he]⟩

#print axioms old_cross
#print axioms joined_private
#print axioms joined_rule
end
end E949.Ranked

