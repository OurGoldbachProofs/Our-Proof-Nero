import RankJoin
import OldMid

namespace E949.Ranked
noncomputable section

variable {R W α : Type} [Fintype R] [Fintype W] [LinearOrder α] [OrderBot α]
    (ht : (R ⊕ (W ⊕ W)) → α)
    (pairRank : (R ⊕ (W ⊕ W)) → (R ⊕ (W ⊕ W)) → α)

/-- The first copy contains the point (a,v) and the distinguished point (p,v).
The difference tested here is 2(p,v) - (a,v). -/
def lowH (p : R → ℚ) (v : W → ℚ) (a : R → ℚ) : Prop :=
  rank ht pairRank (nz (join (p+p-a,v,0))) < height ht (join (a,v,0))

theorem H_left
    (bound : ∀ (i k : W) j, ht j ≤ pairRank (.inr (.inl i)) (.inr (.inr k)))
    (same : ∀ (a : R → ℚ) (b : W → ℚ) j,
      rank ht pairRank (nz (join (a,b,0))) < ht j ↔
      rank ht pairRank (nz (join (a,0,b))) < ht j)
    (p : R → ℚ) (v : W → ℚ) (hv : v ≠ 0) (a : R → ℚ) (b : W → ℚ) :
    joined ht pairRank (a,b,0) (p+p,v,v) ↔ b = v ∧ lowH ht pairRank p v a := by
  have eq : join (a,v,0) - join (p+p,v,v) = -join (p+p-a,0,v) := by
    rw [← map_sub,← map_neg]
    congr 1
    change (a-(p+p),v-v,(0:W → ℚ)-v) = (-(p+p-a),-(0:W → ℚ),-v)
    simp
  have iff : joined ht pairRank (a,v,0) (p+p,v,v) ↔ lowH ht pairRank p v a := by
    unfold joined trigger lowH height
    rw [eq,nz_neg]
    constructor
    · intro h
      by_contra hn
      exact h.not_ge (Finset.sup_le fun j hj => le_of_not_gt fun hlt =>
        hn (((same _ _ j).mpr hlt).trans_le
          (Finset.le_sup (f := ht) hj)))
    · intro h
      by_contra hn
      exact h.not_ge (Finset.sup_le fun j hj => le_of_not_gt fun hlt =>
        hn (((same _ _ j).mp hlt).trans_le
          (Finset.le_sup (f := ht) hj)))
  constructor
  · intro h
    have he : b = v := (joined_private ht pairRank bound _ _ h).resolve_right (Ne.symm hv)
    subst b
    exact ⟨rfl,iff.mp h⟩
  · rintro ⟨he,h⟩
    subst b
    exact iff.mpr h

theorem H_right
    (bound : ∀ (i k : W) j, ht j ≤ pairRank (.inr (.inl i)) (.inr (.inr k)))
    (same : ∀ (a : R → ℚ) (b : W → ℚ),
      height ht (join (a,b,0)) = height ht (join (a,0,b)))
    (p : R → ℚ) (v : W → ℚ) (hv : v ≠ 0) (a : R → ℚ) (b : W → ℚ) :
    joined ht pairRank (a,0,b) (p+p,v,v) ↔ b = v ∧ lowH ht pairRank p v a := by
  have eq : join (a,0,v) - join (p+p,v,v) = -join (p+p-a,v,0) := by
    rw [← map_sub,← map_neg]
    congr 1
    change (a-(p+p),(0:W → ℚ)-v,v-v) = (-(p+p-a),-v,-(0:W → ℚ))
    simp
  have iff : joined ht pairRank (a,0,v) (p+p,v,v) ↔ lowH ht pairRank p v a := by
    unfold joined trigger lowH
    rw [eq,nz_neg,same]
  constructor
  · intro h
    have he : b = v := (joined_private ht pairRank bound _ _ h).resolve_left (Ne.symm hv)
    subst b
    exact ⟨rfl,iff.mp h⟩
  · rintro ⟨he,h⟩
    subst b
    exact iff.mpr h

theorem ranked_old_mid
    (bound : ∀ (i k : W) (j : R), ht (.inl j) ≤ pairRank (.inr (.inl i)) (.inr (.inr k)))
    {S : Set ((R → ℚ) × (W → ℚ))}
    (left : MidClosed (fun x y : (R → ℚ) × (W → ℚ) => joined ht pairRank (x.1,x.2,0) (y.1,y.2,0)) S)
    (right : MidClosed (fun x y : (R → ℚ) × (W → ℚ) => joined ht pairRank (x.1,0,x.2) (y.1,0,y.2)) S) :
    MidClosed (joined ht pairRank) (Old S) :=
  old_mid (fun _ _ => trigger_flip ht pairRank _ _) (old_cross ht pairRank bound) left right

theorem ranked_H
    (bound : ∀ (i k : W) j, ht j ≤ pairRank (.inr (.inl i)) (.inr (.inr k)))
    (compare : ∀ (a : R → ℚ) (b : W → ℚ) j,
      rank ht pairRank (nz (join (a,b,0))) < ht j ↔
      rank ht pairRank (nz (join (a,0,b))) < ht j)
    (same : ∀ (a : R → ℚ) (b : W → ℚ),
      height ht (join (a,b,0)) = height ht (join (a,0,b)))
    {S : Set ((R → ℚ) × (W → ℚ))}
    (left : MidClosed (fun x y : (R → ℚ) × (W → ℚ) => joined ht pairRank (x.1,x.2,0) (y.1,y.2,0)) S)
    (right : MidClosed (fun x y : (R → ℚ) × (W → ℚ) => joined ht pairRank (x.1,0,x.2) (y.1,0,y.2)) S)
    (sym : ∀ x ∈ S, -x ∈ S)
    (p : R → ℚ) (v : W → ℚ) (hv : v ≠ 0) :
    MidRule ht pairRank (join '' enlarge (Old S) (p+p,v,v)) ↔
    ¬ ∃ r, (p+r,v) ∈ S ∧ lowH ht pairRank p v (p+r) := by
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
  rw [joined_rule]
  refine H_mid p v hv h2 h3 (joined ht pairRank) (lowH ht pairRank p v)
    (ranked_old_mid ht pairRank (fun i k j => bound i k (.inl j)) left right) sym
    (fun _ _ => trigger_flip ht pairRank _ _) ?_ ?_
    (H_left ht pairRank bound compare p v hv) (H_right ht pairRank bound same p v hv)
  · intro x y h
    unfold joined
    rw [map_neg,map_neg]
    exact trigger_neg ht pairRank _ _ h
  · unfold joined
    rw [map_neg]
    exact trigger_opp ht pairRank _

#print axioms ranked_old_mid
#print axioms ranked_H
end
end E949.Ranked

