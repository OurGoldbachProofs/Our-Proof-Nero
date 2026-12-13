import HistoryPrivate

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

/-- The geometrical conclusions from the first two paragraphs of the
    non-propagation argument. The original active coordinate is forced into
    the new offsets on one of the petals, and the new mark is higher. -/
theorem new_geometry
    (D : Twin l r) {level : α}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True level)
    (hl : Relabels l left) (hr : Relabels r right)
    {p : X.coord → ℚ} {j : X.coord} (ne : l j ≠ r j) (marked : p j ≠ 0)
    (spec : Y.spectrum = (left '' X.spectrum ∪ right '' X.spectrum) ∪
      {left p + right p, -(left p + right p)})
    {U : Set (Y.coord → ℚ)} {q d : Y.coord → ℚ} {k : Y.coord} {c : ℚ}
    (h : OrientedPair Y.ht Y.pair Y.spectrum U q d k c)
    (new : ∃ w ∈ tests q U d, w = left p + right p ∨ w = -(left p + right p)) :
    let t := left p + right p
    D.side k = none ∧ Y.ht (l j) < Y.ht k ∧
    ∃ b : Bool, (∀ i ∈ active U, D.side i ≠ some (!b)) ∧
      (∀ w ∈ tests q U d, w ≠ t → w ≠ -t → ∀ i, D.side i = some b → w i = 0) ∧
      (∀ i, D.side i = some b → t i ≠ 0 → i ∈ active U) ∧
      (∀ i, D.side i = some (!b) → ∀ w ∈ tests q U d, w i ≠ 0 ↔ t i ≠ 0) := by
  let t := left p + right p
  have root := new_root D hl hr (fun i => T.same trivial i (Set.mem_univ _)) spec h new
  obtain ⟨b,off⟩ := offsets_side h
    (fun a b e => ranked_cross D T a b k e (Or.inl trivial))
  have old : ∀ w ∈ tests q U d, w ≠ t → w ≠ -t →
      ∀ i j, w i ≠ 0 → w j ≠ 0 → together (D.side i) (D.side j) := by
    intro w hw hw1 hw2 i j wi wj
    have mem : w ∈ Y.spectrum := by
      rcases hw with rfl|⟨u,hu,rfl⟩
      · exact h.diff
      · exact h.points _ hu
    rw [spec] at mem
    rcases mem with (⟨x,_,rfl⟩|⟨x,_,rfl⟩)|eq
    · have a : i ∈ Set.range l := by by_contra n; exact wi (hl.2 _ _ n)
      have b' : j ∈ Set.range l := by by_contra n; exact wj (hl.2 _ _ n)
      obtain ⟨u,rfl⟩ := a
      obtain ⟨v,rfl⟩ := b'
      by_contra sep
      cases shared_branch _ _ _ (D.ls u) (D.ls v) sep
    · have a : i ∈ Set.range r := by by_contra n; exact wi (hr.2 _ _ n)
      have b' : j ∈ Set.range r := by by_contra n; exact wj (hr.2 _ _ n)
      obtain ⟨u,rfl⟩ := a
      obtain ⟨v,rfl⟩ := b'
      by_contra sep
      cases shared_branch _ _ _ (D.rs u) (D.rs v) sep
    · exact False.elim ((show w = t ∨ w = -t from eq).elim hw1 hw2)
  have facts := private_support h new (new_both D hl hr ne marked) old b off
  refine ⟨root,?_,b,off,facts⟩
  have val := twin_values D hl hr p j ne
  have sep := D.separated ne
  cases b with
  | false =>
    have used := facts.2.1 _ sep.1 (by rwa [val.1])
    exact lt_of_le_of_lt (ht_le_rank Y.ht Y.pair used) h.small
  | true =>
    have used := facts.2.1 _ sep.2 (by rwa [val.2])
    rw [T.same trivial j (Set.mem_univ _)]
    exact lt_of_le_of_lt (ht_le_rank Y.ht Y.pair used) h.small

#print axioms new_geometry
end E949.History
