import HistoryOld

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {ι ν α : Type} [LinearOrder α] [OrderBot α] [Fintype ν]
  {ht : ν → α} {rk : ν → ν → α} {S U : Set (ν → ℚ)}
  {q d t : ν → ℚ} {k : ν} {c : ℚ}

theorem test_common (h : OrientedPair ht rk S U q d k c) {i : ν} (hi : i ∉ active U)
    {w : ν → ℚ} (hw : w ∈ tests q U d) : w i ≠ 0 ↔ q i ≠ 0 := by
  rcases hw with rfl|⟨u,hu,rfl⟩
  · exact h.diff_ne i hi
  · exact h.point_ne i hi hu

theorem old_exists (h : OrientedPair ht rk S U q d k c) (t : ν → ℚ) :
    ∃ w ∈ tests q U d, w ≠ t ∧ w ≠ -t := by
  by_contra! hn
  have sign : ∀ w ∈ tests q U d, w = t ∨ w = -t := by
    intro w hw
    exact or_iff_not_imp_left.mpr (hn w hw)
  obtain ⟨u,hu⟩ := h.ne
  have uk : u k = 0 := by
    by_contra he
    exact h.marked_outside (mem_active.mpr ⟨u,hu,he⟩)
  exact not_all_new h.mark (h.outside k h.marked_outside)
    (show (q+u) k = q k by rw [Pi.add_apply,uk,add_zero])
    h.pos h.lt (sign d (Or.inl rfl)) (sign (q+u) (Or.inr ⟨u,hu,rfl⟩))

variable {l r : ι → ν} {left right : (ι → ℚ) → (ν → ℚ)}

theorem twin_values (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    (p : ι → ℚ) (i : ι) (ne : l i ≠ r i) :
    (left p + right p) (l i) = p i ∧ (left p + right p) (r i) = p i := by
  have notR : l i ∉ Set.range r := by
    rintro ⟨a,ha⟩
    have he := congrArg D.fold ha
    rw [D.right,D.left] at he
    exact ne (ha.symm.trans (congrArg r he))
  have notL : r i ∉ Set.range l := by
    rintro ⟨a,ha⟩
    have he := congrArg D.fold ha
    rw [D.left,D.right] at he
    exact ne ((congrArg l he.symm).trans ha)
  simp [hl.1,hr.1,hl.2 p _ notL,hr.2 p _ notR]

theorem old_single (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    {A : Set (ι → ℚ)} {w : ν → ℚ} (hw : w ∈ left '' A ∪ right '' A)
    (i : ι) (ha : w (l i) ≠ 0) (hb : w (r i) ≠ 0) : l i = r i := by
  rcases hw with ⟨v,_,rfl⟩|⟨v,_,rfl⟩
  · have mem : r i ∈ Set.range l := by by_contra h; exact hb (hl.2 _ _ h)
    obtain ⟨a,e⟩ := mem
    have he := congrArg D.fold e
    rw [D.left,D.right] at he
    exact (congrArg l he.symm).trans e
  · have mem : l i ∈ Set.range r := by by_contra h; exact ha (hr.2 _ _ h)
    obtain ⟨a,e⟩ := mem
    have he := congrArg D.fold e
    rw [D.right,D.left] at he
    exact e.symm.trans (congrArg r he)

/-- When the new opposite pair occurs in a later witness, its marked
    coordinate cannot lie on a private petal. -/
theorem new_root (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    {A : Set (ι → ℚ)} {p : ι → ℚ}
    (same : ∀ i, ht (l i) = ht (r i))
    (spec : S = (left '' A ∪ right '' A) ∪ {left p + right p, -(left p + right p)})
    (h : OrientedPair ht rk S U q d k c)
    (new : ∃ w ∈ tests q U d, w = left p + right p ∨ w = -(left p + right p)) :
    D.side k = none := by
  obtain ⟨w,hw,sign⟩ := new
  obtain ⟨v,hv,ne,opp⟩ := old_exists h (left p + right p)
  have old : v ∈ left '' A ∪ right '' A := by
    have mem : v ∈ S := by
      rcases hv with rfl|⟨u,hu,rfl⟩
      · exact h.diff
      · exact h.points _ hu
    rw [spec] at mem
    exact (show v ∈ left '' A ∪ right '' A ∨
      v = left p + right p ∨ v = -(left p + right p) from mem).resolve_right
      (fun a => a.elim ne opp)
  let i := D.fold k
  have eq : l i = r i := by
    by_contra diff
    have vals := twin_values D hl hr p i diff
    have we : w (l i) = w (r i) := by
      rcases sign with rfl|rfl <;> simp [vals.1,vals.2]
    have wk := (test_common h h.marked_outside hw).mpr h.mark
    have leftEq : w (l i) = w k ∧ ht (l i) = ht k := by
      rcases D.cover k with e|e
      · exact ⟨congrArg w e,congrArg ht e⟩
      · exact ⟨we.trans (congrArg w e),(same i).trans (congrArg ht e)⟩
    have transfer : ∀ a, w a = w k → ht a = ht k → v a ≠ 0 := by
      intro a ea ha
      have out : a ∉ active U :=
        fun ha' => h.small.not_ge (ha.symm.le.trans (ht_le_rank ht rk ha'))
      exact (test_common h out hv).mpr ((test_common h out hw).mp (by rwa [ea]))
    exact diff (old_single D hl hr old i (transfer _ leftEq.1 leftEq.2)
      (transfer _ (we.symm.trans leftEq.1) ((same i).symm.trans leftEq.2)))
  have a := D.ls i
  have b := D.rs i
  have lk : l i = k := (D.cover k).elim id (fun e => eq.trans e)
  rw [lk] at a
  rw [← eq,lk] at b
  unfold together at a b
  grind

#print axioms new_root
end E949.History
