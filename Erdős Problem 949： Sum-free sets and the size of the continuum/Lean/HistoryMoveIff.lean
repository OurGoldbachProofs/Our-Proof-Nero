import HistoryMoveIffTrigger

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}


theorem no_midpoint (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    {p : X.coord → ℚ} {j : X.coord} (ne : l j ≠ r j) (marked : p j ≠ 0)
    (u : X.coord → ℚ) (hu : ∀ i, l i ≠ r i → u i = 0) :
    mid (left (p+u)) (left p + right p) ∉
      (left '' X.spectrum ∪ right '' X.spectrum) ∪ {left p + right p, -(left p + right p)} := by
  have vals := twin_values D hl hr p j ne
  have a : mid (left (p+u)) (left p + right p) (l j) = p j := by
    unfold mid
    rw [vals.1,hl.1,Pi.add_apply,hu j ne]
    ring
  have b : mid (left (p+u)) (left p + right p) (r j) = p j / 2 := by
    unfold mid
    rw [vals.2,(private_zero D hl hr _ ne).1,zero_add]
  rintro (old|fresh)
  · exact ne (old_single D hl hr old j (by rwa [a]) (by rw [b]; exact div_ne_zero marked (by norm_num)))
  · change mid (left (p+u)) (left p + right p) = left p + right p ∨
      mid (left (p+u)) (left p + right p) = -(left p + right p) at fresh
    rcases fresh with e|e
    · have eq := congrFun e (r j)
      rw [b,vals.2] at eq
      exact marked (by linarith)
    · have eq := congrFun e (r j)
      rw [b,Pi.neg_apply,vals.2] at eq
      exact marked (by linarith)

theorem plus_neg_mid {ι : Type} [Fintype ι]
    (ht : ι → α) (rk : ι → ι → α) (A : Set (ι → ℚ))
    (t : ι → ℚ) (sym : ∀ x ∈ A, -x ∈ A)
    (old : MidRule ht rk A) (safe : ∀ x ∈ A, ¬ trigger ht rk x t) :
    MidRule ht rk (A ∪ {t,-t}) := by
  have other : ∀ x ∈ A, ¬ trigger ht rk x (-t) := by
    intro x hx h
    have tr := trigger_neg ht rk _ _ h
    rw [neg_neg] at tr
    exact safe _ (sym _ hx) tr
  intro x hx y hy tr
  change x ∈ A ∨ x = t ∨ x = -t at hx
  change y ∈ A ∨ y = t ∨ y = -t at hy
  have self : ∀ z : ι → ℚ, mid z z = z := by
    intro z
    funext i
    unfold mid
    ring
  rcases hx with hx|rfl|rfl <;> rcases hy with hy|rfl|rfl
  · exact Or.inl (old _ hx _ hy tr)
  · exact False.elim (safe x hx tr)
  · exact False.elim (other x hx tr)
  · exact False.elim (safe y hy (trigger_flip ht rk _ _ tr))
  · exact Or.inr (Or.inl (self _))
  · exact False.elim (trigger_opp ht rk _ tr)
  · exact False.elim (other y hy (trigger_flip ht rk _ _ tr))
  · exact False.elim (trigger_opp ht rk _ (trigger_flip ht rk _ _ tr))
  · exact Or.inr (Or.inr (self _))

/-- R001 Lemma 2 for arbitrary full frames and actual embeddings. -/
theorem move_II (gx : Good (full X)) (D : Twin l r) {level : α}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True level)
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    {p : X.coord → ℚ} {j : X.coord} (ne : l j ≠ r j) (marked : p j ≠ 0)
    (spec : Y.spectrum = (left '' X.spectrum ∪ right '' X.spectrum) ∪
      {left p + right p, -(left p + right p)}) :
    Good (full Y) ↔ ¬ ∃ u, (∀ i, l i ≠ r i → u i = 0) ∧ p+u ∈ X.spectrum ∧
      (p-u ∈ X.spectrum ∨ rank X.ht X.pair (nz (p+p-(p+u))) < height X.ht (p+u)) := by
  obtain ⟨sym,free,old⟩ := move_old gx D T hl hr bl br
  have ff := move_free D hl hr ne marked free sym
  change ((∀ v ∈ Y.spectrum, -v ∈ Y.spectrum) ∧ Free Y.spectrum ∧ MidRule Y.ht Y.pair Y.spectrum) ↔ _
  rw [spec, ff]
  constructor
  · rintro ⟨_,np,midrule⟩ ⟨u,hu,hx,hp|hh⟩
    · exact np ⟨u,hu,hx,hp⟩
    · have tr := (marker_trigger hl hr br (fun i => T.same trivial i (Set.mem_univ _)) p u hu).mpr hh
      exact no_midpoint (X := X) (Y := Y) D hl hr ne marked u hu
        (midrule _ (Or.inl (Or.inl ⟨_,hx,rfl⟩)) _ (Or.inr (Or.inl rfl)) tr)
  · intro no
    refine ⟨?_,?_,?_⟩
    · intro x hx
      change x ∈ left '' X.spectrum ∪ right '' X.spectrum ∨
        x = left p + right p ∨ x = -(left p + right p) at hx
      rcases hx with h|rfl|rfl
      · exact Or.inl (sym _ h)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (neg_neg _))
    · rintro ⟨u,hu,hx,hp⟩
      exact no ⟨u,hu,hx,Or.inl hp⟩
    · apply plus_neg_mid _ _ _ _ sym old
      intro w hw tr
      obtain ⟨u,hu,hx,hh⟩ := trigger_marker D T hl hr bl br ne marked hw tr
      exact no ⟨u,hu,hx,Or.inr hh⟩

#print axioms move_I
#print axioms move_II
end E949.History
