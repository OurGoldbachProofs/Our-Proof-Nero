import HistoryMoveIffCore
namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}


theorem transport_low (hl : Relabels l left) (hr : Relabels r right)
    (br : Branch X Y Set.univ r) (same : ∀ i, Y.ht (l i) = Y.ht (r i))
    (x y : X.coord → ℚ) :
    rank Y.ht Y.pair (nz (right y)) < height Y.ht (left x) ↔
    rank X.ht X.pair (nz y) < height X.ht x := by
  have mapnz : nz (right y) = (nz y).image r := by
    ext j
    rw [mem_nz, Finset.mem_image]
    constructor
    · intro h
      have mem : j ∈ Set.range r := by by_contra hn; exact h (hr.2 _ _ hn)
      obtain ⟨i,rfl⟩ := mem
      exact ⟨i,mem_nz.mpr (by rwa [hr.1] at h),rfl⟩
    · rintro ⟨i,hi,rfl⟩
      rw [hr.1]
      exact mem_nz.mp hi
  rw [mapnz]
  constructor
  · intro h
    by_contra! n
    apply h.not_ge
    apply Finset.sup_le
    intro j hj
    have mem : j ∈ Set.range l := by
      by_contra hn
      exact mem_nz.mp hj (hl.2 _ _ hn)
    obtain ⟨i,rfl⟩ := mem
    apply le_of_not_gt
    intro hi
    rw [same] at hi
    have low := (br.comparison i (Set.mem_univ _) (nz y) (fun _ _ => Set.mem_univ _)).mpr hi
    exact low.not_ge ((Finset.le_sup (f := X.ht) (mem_nz.mpr
      (show x i ≠ 0 by simpa only [hl.1] using mem_nz.mp hj))).trans n)
  · intro h
    by_contra! n
    apply h.not_ge
    apply Finset.sup_le
    intro i hi
    apply le_of_not_gt
    intro low
    have lifted := (br.comparison i (Set.mem_univ _) (nz y) (fun _ _ => Set.mem_univ _)).mp low
    rw [← same] at lifted
    have mem : l i ∈ nz (left x) := mem_nz.mpr (by rw [hl.1]; exact mem_nz.mp hi)
    exact lifted.not_ge ((Finset.le_sup (f := Y.ht) mem).trans n)

theorem marker_trigger (hl : Relabels l left) (hr : Relabels r right)
    (br : Branch X Y Set.univ r) (same : ∀ i, Y.ht (l i) = Y.ht (r i))
    (p u : X.coord → ℚ) (hu : ∀ i, l i ≠ r i → u i = 0) :
    trigger Y.ht Y.pair (left (p+u)) (left p + right p) ↔
    rank X.ht X.pair (nz (p+p-(p+u))) < height X.ht (p+u) := by
  have diff : left (p+u) - (left p + right p) = -right (p+p-(p+u)) := by
    rw [hl.add,root_same hl hr hu]
    have balance : right (p+p-(p+u)) + right u = right p := by
      rw [← hr.add,show p+p-(p+u)+u = p by abel]
    conv_lhs => rhs; rhs; rw [← balance]
    abel
  unfold trigger
  rw [diff,nz_neg]
  exact transport_low hl hr br same _ _

theorem marker_of_trigger (hl : Relabels l left) (hr : Relabels r right)
    (br : Branch X Y Set.univ r) (same : ∀ i, Y.ht (l i) = Y.ht (r i))
    (zero : ∀ x : X.coord → ℚ, ∀ i, l i ≠ r i → left x (r i) = 0 ∧ right x (l i) = 0)
    (cross : ∀ i k, l i ≠ r i → l k ≠ r k → ∀ z, Y.ht z ≤ rank Y.ht Y.pair {l i,r k})
    (disjoint : ∀ i k, l i ≠ r i → l i ≠ r k)
    {p : X.coord → ℚ} {j : X.coord} (ne : l j ≠ r j) (marked : p j ≠ 0)
    {x : X.coord → ℚ} (hx : x ∈ X.spectrum)
    (tr : trigger Y.ht Y.pair (left x) (left p + right p)) :
    ∃ u, (∀ i, l i ≠ r i → u i = 0) ∧ p+u ∈ X.spectrum ∧
      rank X.ht X.pair (nz (p+p-(p+u))) < height X.ht (p+u) := by
  have root : ∀ i, l i ≠ r i → (x-p) i = 0 := by
    intro i hi
    by_contra n
    apply no_cross Y.ht (pairClosure Y.ht Y.pair) (left x) (left p + right p)
      (disjoint i j hi) _ _ (fun z _ _ => cross i j hi ne z)
      ((trigger_pairClosure Y.ht Y.pair _ _).mpr tr)
    · rw [hl.1,Pi.add_apply,hl.1,(zero _ i hi).2,add_zero]
      exact fun e => n (sub_eq_zero.mpr e)
    · rw [(zero _ j ne).1,Pi.add_apply,(zero _ j ne).1,hr.1,zero_add]
      exact Ne.symm marked
  refine ⟨x-p,root,by rwa [show p+(x-p) = x by abel],?_⟩
  apply (marker_trigger hl hr br same p _ root).mp
  rwa [show p+(x-p) = x by abel]

theorem trigger_marker (D : Twin l r) {level : α}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True level)
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    {p : X.coord → ℚ} {j : X.coord} (ne : l j ≠ r j) (marked : p j ≠ 0)
    {w : Y.coord → ℚ} (hw : w ∈ left '' X.spectrum ∪ right '' X.spectrum)
    (tr : trigger Y.ht Y.pair w (left p + right p)) :
    ∃ u, (∀ i, l i ≠ r i → u i = 0) ∧ p+u ∈ X.spectrum ∧
      rank X.ht X.pair (nz (p+p-(p+u))) < height X.ht (p+u) := by
  have same := fun i => T.same trivial i (Set.mem_univ _)
  have cross : ∀ i k, l i ≠ r i → l k ≠ r k → ∀ z, Y.ht z ≤ rank Y.ht Y.pair {l i,r k} :=
    fun i k hi hk z => ordered_cross D T _ _ z (D.separated hi).1 (D.separated hk).2 (Or.inl trivial)
  rcases hw with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · refine marker_of_trigger hl hr br same (fun x _ hi => private_zero D hl hr x hi)
      cross ?_ ne marked hx tr
    intro i k hi he
    have eq := T.overlap i (Set.mem_univ _) k (Set.mem_univ _) he
    subst k
    exact hi he
  · rw [add_comm (left p)] at tr
    obtain ⟨u,hu,hx',hh⟩ := marker_of_trigger hr hl bl (fun i => (same i).symm)
      (fun x _ hi => (private_zero D hl hr x hi.symm).symm)
      (fun i k hi hk z => by rw [Finset.pair_comm]; exact cross k i hk.symm hi.symm z)
      (fun i k hi he => by
        have eq := T.overlap k (Set.mem_univ _) i (Set.mem_univ _) he.symm
        subst k
        exact hi he) ne.symm marked hx tr
    exact ⟨u,fun i hi => hu i hi.symm,hx',hh⟩

#print axioms trigger_marker
end E949.History
