import Slice
import MidCopy

namespace E949.Ranked
noncomputable section
open scoped Classical
variable {ι α : Type} [Fintype ι] [LinearOrder α] [OrderBot α]
    (ht : ι → α) (pairRank : ι → ι → α)

def trigger (x y : ι → ℚ) : Prop := rank ht pairRank (nz (x-y)) < height ht x

theorem trigger_iff (x y : ι → ℚ) :
    trigger ht pairRank x y ↔
      ∃ i, x i ≠ 0 ∧ rank ht pairRank (nz (x-y)) < ht i := by
  constructor
  · intro h
    by_contra! hn
    exact (not_le_of_gt h) (Finset.sup_le fun i hi => hn i (mem_nz.mp hi))
  · rintro ⟨i,hi,hl⟩
    exact hl.trans_le (Finset.le_sup (f := ht) (mem_nz.mpr hi))

theorem trigger_common (x y : ι → ℚ) (h : trigger ht pairRank x y) :
    ∃ i, x i ≠ 0 ∧ y i = x i ∧ rank ht pairRank (nz (x-y)) < ht i := by
  obtain ⟨i,hi,hl⟩ := (trigger_iff ht pairRank x y).mp h
  refine ⟨i,hi,?_,hl⟩
  by_contra he
  exact hl.not_ge (ht_le_rank ht pairRank (mem_nz.mpr (by
    rw [Pi.sub_apply]
    exact sub_ne_zero.mpr (Ne.symm he))))

theorem nz_neg (x : ι → ℚ) : nz (-x) = nz x := by
  ext i
  simp

theorem trigger_flip (x y : ι → ℚ) (h : trigger ht pairRank x y) :
    trigger ht pairRank y x := by
  obtain ⟨i,hi,he,hl⟩ := trigger_common ht pairRank _ _ h
  apply (trigger_iff ht pairRank y x).mpr
  exact ⟨i,by rwa [he],by rw [← neg_sub x y,nz_neg]; exact hl⟩

theorem trigger_neg (x y : ι → ℚ) (h : trigger ht pairRank x y) :
    trigger ht pairRank (-x) (-y) := by
  unfold trigger height
  rw [show -x - -y = -(x-y) by abel,nz_neg,nz_neg]
  exact h

theorem trigger_opp (x : ι → ℚ) : ¬ trigger ht pairRank x (-x) := by
  intro h
  obtain ⟨i,hi,he,_⟩ := trigger_common ht pairRank _ _ h
  rw [Pi.neg_apply] at he
  exact hi (by linarith)

theorem trigger_rule (S : Set (ι → ℚ)) :
    MidRule ht pairRank S ↔ MidClosed (trigger ht pairRank) S := by
  constructor
  · intro h x hx y hy hd
    refine ⟨mid x y,h x hx y hy hd,?_⟩
    funext i
    simp only [Pi.add_apply,mid]
    ring
  · intro h x hx y hy hd
    obtain ⟨z,hz,he⟩ := h x hx y hy hd
    have eq : mid x y = z := by
      funext i
      have e := congrFun he i
      simp only [Pi.add_apply] at e
      unfold mid
      linarith
    exact eq.symm ▸ hz

theorem pair_le_rank {D : Finset ι} {i k : ι} (hi : i ∈ D) (hk : k ∈ D)
    (hne : i ≠ k) : pairRank i k ≤ rank ht pairRank D := by
  unfold rank
  apply le_trans _ le_sup_right
  apply le_trans _ (Finset.le_sup (f := fun j => D.sup fun l =>
    if j = l then ⊥ else pairRank j l) hi)
  simpa only [if_neg hne] using
    (Finset.le_sup (f := fun l => if i = l then ⊥ else pairRank i l) hk)

/-- In operation I a cross pair dominates every possible common height. -/
theorem no_cross (x y : ι → ℚ) {i k : ι} (hne : i ≠ k)
    (hi : x i ≠ y i) (hk : x k ≠ y k)
    (bound : ∀ j, x j ≠ 0 → y j = x j → ht j ≤ pairRank i k) :
    ¬ trigger ht pairRank x y := by
  intro h
  obtain ⟨j,hj,he,hl⟩ := trigger_common ht pairRank _ _ h
  exact hl.not_ge ((bound j hj he).trans (pair_le_rank ht pairRank
    (mem_nz.mpr (by rw [Pi.sub_apply]; exact sub_ne_zero.mpr hi))
    (mem_nz.mpr (by rw [Pi.sub_apply]; exact sub_ne_zero.mpr hk)) hne))

#print axioms trigger_rule
#print axioms trigger_flip
#print axioms trigger_neg
#print axioms trigger_opp
#print axioms no_cross
end
end E949.Ranked

