import HistoryTwin
import HistoryPadding
import HistoryWitness

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α]
  {X Y : Frame α} {l r : X.coord → Y.coord} {strong : Prop} {level : α}

theorem ranked_pair_le {ι : Type} (h : ι → α) (ρ : ι → ι → α)
    (i j : ι) (ne : i ≠ j) :
    ρ i j ≤ rank h ρ {i,j} := by
  let D : Finset ι := {i,j}
  have hi : i ∈ D := by simp [D]
  have hj : j ∈ D := by simp [D]
  have t := Finset.le_sup (f := fun k => if i = k then (⊥ : α) else ρ i k) hj
  rw [if_neg ne] at t
  exact (t.trans (Finset.le_sup (f := fun a => D.sup fun k =>
    if a = k then (⊥ : α) else ρ a k) hi)).trans le_sup_right

variable (D : Twin l r)
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure strong level)
include T

theorem ordered_cross (a b k : Y.coord) (ha : D.side a = some false)
    (hb : D.side b = some true) (hk : strong ∨ D.side k = none) :
    Y.ht k ≤ rank Y.ht Y.pair {a,b} := by
  have la := D.onL a (Or.inr (Or.inr ha))
  have rb := D.onR b (Or.inr (Or.inr hb))
  have pa : D.fold a ∈ petal Set.univ l r := by
    refine ⟨Set.mem_univ _, ?_⟩
    intro e
    have bad := D.rs (D.fold a)
    rw [← e, la, ha] at bad
    simp [together] at bad
  have pb : D.fold b ∈ petal Set.univ l r := by
    refine ⟨Set.mem_univ _, ?_⟩
    intro e
    have bad := D.ls (D.fold b)
    rw [e, rb, hb] at bad
    simp [together] at bad
  have root : strong ∨ l (D.fold k) = r (D.fold k) :=
    hk.imp_right (fun h => (D.onL k (Or.inl h)).trans (D.onR k (Or.inl h)).symm)
  have bound := T.cross _ pa _ pb (D.fold k) (Set.mem_univ _) root
  rw [la, rb] at bound
  have ne : a ≠ b := by intro e; rw [e,hb] at ha; contradiction
  apply le_trans _ (ranked_pair_le _ _ _ _ ne)
  rcases D.cover k with he|he
  · exact (congrArg Y.ht he).symm.le.trans bound.1
  · exact (congrArg Y.ht he).symm.le.trans bound.2

theorem ranked_cross (a b k : Y.coord) (small : low Y.ht Y.pair a b k)
    (hk : strong ∨ D.side k = none) : together (D.side a) (D.side b) := by
  by_contra h
  have sep : (D.side a = some false ∧ D.side b = some true) ∨
      (D.side a = some true ∧ D.side b = some false) := by
    revert h
    generalize D.side a = x
    generalize D.side b = y
    cases x with
    | none => simp [together]
    | some i =>
      cases y with
      | none => simp [together]
      | some j => cases i <;> cases j <;> simp [together]
  apply not_le_of_gt (show rank Y.ht Y.pair {a,b} < Y.ht k from small)
  rcases sep with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ordered_cross D T a b k ha hb hk
  · rw [Finset.pair_comm]
    exact ordered_cross D T b a k hb ha hk

theorem ranked_copy {σ : Type} {edge : X.coord → X.coord → Prop}
    {source : X.coord → σ} {allowed : σ → σ → σ → Prop}
    (old : Threshold edge (low X.ht X.pair) source allowed)
    (left : Branch X Y Set.univ l) (right : Branch X Y Set.univ r) :
    Threshold (fun a b => edge (D.fold a) (D.fold b) ∧ (strong ∨ together (D.side a) (D.side b)))
      (low Y.ht Y.pair) (source ∘ D.fold) allowed := by
  apply threshold_copy old D.fold D.side strong _ D.injective (ranked_cross D T)
  apply copy_comparison D.fold D.side strong Y.ht
    (fun a b => rank Y.ht Y.pair {a,b}) (low X.ht X.pair) _ (D.equal_height T)
  intro s a b k ha hb hk h
  cases s with
  | false =>
    apply (left.comparison (D.fold k) (Set.mem_univ _) {D.fold a,D.fold b}
      (fun _ _ => Set.mem_univ _)).mpr
    simpa only [Finset.image_insert,Finset.image_singleton,D.onL a ha,D.onL b hb,D.onL k hk] using h
  | true =>
    apply (right.comparison (D.fold k) (Set.mem_univ _) {D.fold a,D.fold b}
      (fun _ _ => Set.mem_univ _)).mpr
    simpa only [Finset.image_insert,Finset.image_singleton,D.onR a ha,D.onR b hb,D.onR k hk] using h

#print axioms ranked_copy
end
end E949.History
