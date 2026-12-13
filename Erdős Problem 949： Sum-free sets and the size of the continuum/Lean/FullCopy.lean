import RankCopy
import RankAlign

namespace E949.Ranked
noncomputable section

theorem free_image {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (S : Set A) : Free (e '' S) ↔ Free S := by
  constructor
  · intro h x hx y hy hz
    exact h _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ⟨x+y,hz,map_add e x y⟩
  · rintro h _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ⟨z,hz,he⟩
    rw [← map_add] at he
    exact h x hx y hy ((e.injective he) ▸ hz : x+y ∈ S)

variable {R W α : Type} [Fintype R] [Fintype W] [LinearOrder α] [OrderBot α]
    (ht : (R ⊕ (W ⊕ W)) → α)
    (pairRank : (R ⊕ (W ⊕ W)) → (R ⊕ (W ⊕ W)) → α)
    {S : Set ((R → ℚ) × (W → ℚ))}

/-- Operation I needs no alignment between the two lists of heights. -/
theorem operation_I
    (bound : ∀ (i k : W) (j : R), ht (.inl j) ≤ pairRank (.inr (.inl i)) (.inr (.inr k)))
    (free : Free S)
    (left : MidClosed (fun x y : (R → ℚ) × (W → ℚ) =>
      joined ht pairRank (x.1,x.2,0) (y.1,y.2,0)) S)
    (right : MidClosed (fun x y : (R → ℚ) × (W → ℚ) =>
      joined ht pairRank (x.1,0,x.2) (y.1,0,y.2)) S) :
    Free (join '' Old S) ∧ MidRule ht pairRank (join '' Old S) :=
  ⟨(free_image join _).mpr (old_free free),
    (joined_rule ht pairRank _).mpr (ranked_old_mid ht pairRank bound left right)⟩

theorem right_mid
    (same : ∀ i : W, ht (.inr (.inl i)) = ht (.inr (.inr i)))
    (compare : aligned ht pairRank)
    (left : MidClosed (fun x y : (R → ℚ) × (W → ℚ) =>
      joined ht pairRank (x.1,x.2,0) (y.1,y.2,0)) S) :
    MidClosed (fun x y : (R → ℚ) × (W → ℚ) =>
      joined ht pairRank (x.1,0,x.2) (y.1,0,y.2)) S := by
  rintro ⟨a,b⟩ hx ⟨c,d⟩ hy hd
  apply left (a,b) hx (c,d) hy
  change joined ht pairRank (a,0,b) (c,0,d) at hd
  change joined ht pairRank (a,b,0) (c,d,0)
  unfold joined trigger at hd ⊢
  rw [← map_sub,show (a,0,b) - (c,0,d) = (a-c,(0 : W → ℚ),b-d) by
    change (a-c,(0: W → ℚ)-0,b-d) = _
    rw [sub_self], ← equal_height ht same] at hd
  rw [← map_sub,show (a,b,0) - (c,d,0) = (a-c,b-d,(0 : W → ℚ)) by
    change (a-c,b-d,(0 : W → ℚ)-0) = _
    rw [sub_self]]
  by_contra hn
  exact hd.not_ge (Finset.sup_le fun j hj => le_of_not_gt fun hlt =>
    hn (((compare _ _ j).mpr hlt).trans_le (Finset.le_sup (f := ht) hj)))

/-- R001 Lemma 2. A copy of the spectrum passes both admissibility checks
exactly if neither P nor H occurs in the original branch. -/
theorem operation_II
    (bound : ∀ (i k : W) j, ht j ≤ pairRank (.inr (.inl i)) (.inr (.inr k)))
    (same : ∀ i : W, ht (.inr (.inl i)) = ht (.inr (.inr i)))
    (compare : aligned ht pairRank)
    (free : Free S) (sym : ∀ x ∈ S, -x ∈ S)
    (left : MidClosed (fun x y : (R → ℚ) × (W → ℚ) =>
      joined ht pairRank (x.1,x.2,0) (y.1,y.2,0)) S)
    (p : R → ℚ) (v : W → ℚ) (hv : v ≠ 0) :
    (Free (join '' enlarge (Old S) (p+p,v,v)) ∧
      MidRule ht pairRank (join '' enlarge (Old S) (p+p,v,v))) ↔
    ¬ ∃ r, (p+r,v) ∈ S ∧ ((p-r,v) ∈ S ∨ lowH ht pairRank p v (p+r)) := by
  have h2 : v+v ≠ 0 := by
    intro he
    apply hv
    funext i
    have hi := congrFun he i
    simp only [Pi.add_apply,Pi.zero_apply] at hi ⊢
    linarith
  have h3 : v+v ≠ -v := by
    intro he
    apply hv
    funext i
    have hi := congrFun he i
    simp only [Pi.add_apply,Pi.neg_apply,Pi.zero_apply] at hi ⊢
    linarith
  rw [free_image,copy_free free sym p v hv h2 h3,
    ranked_H ht pairRank bound compare (equal_height ht same)
      left (right_mid ht pairRank same compare left) sym p v hv]
  constructor
  · rintro ⟨hp,hh⟩ ⟨r,hr,h|h⟩
    · exact hp ⟨r,hr,h⟩
    · exact hh ⟨r,hr,h⟩
  · intro h
    constructor
    · rintro ⟨r,hr,hp⟩
      exact h ⟨r,hr,Or.inl hp⟩
    · rintro ⟨r,hr,hh⟩
      exact h ⟨r,hr,Or.inr hh⟩

#print axioms operation_I
#print axioms operation_II
end
end E949.Ranked

