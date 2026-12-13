import HistoryBack

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

/-- R001 §3. A witness using only old test points comes entirely from
    one old branch. The centre and all offsets are pulled back together. -/
theorem old_danger
    (gx : Good (full X)) (gy : Good (full Y))
    (D : Twin l r) {strong : Prop} {level : α}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure strong level)
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    (sub : left '' X.spectrum ∪ right '' X.spectrum ⊆ Y.spectrum)
    {p j U} (d : Danger Y p j U)
    {x y a b} (hx : Mix p U x a) (hy : Mix p U y b)
    (test : tests p U (x-y) ⊆ left '' X.spectrum ∪ right '' X.spectrum) :
    LiftedDanger X Y l left p j U ∨ LiftedDanger X Y r right p j U := by
  have all := valid_initial Y (fun _ _ _ => True) (fun _ _ _ _ => trivial)
  have one : ∃ c, ∀ t ∈ tests p U (x-y), OnSide D.side t c := by
    obtain ⟨hj,small,hu,_,hp,neg,_⟩ := d
    have hd : x-y ∈ Y.spectrum := sub (test (Or.inl rfl))
    apply (witness_graph Y.ht Y.pair gy.2.2 gy.1 gy.2.1 hj small hu hp neg hx hy hd
      all.1 all.2).2.2 D.side (fun root i k h => ranked_cross D T i k j h (Or.inr root))
    intro t ht i k hi hk
    rcases test ht with ⟨v,_,rfl⟩|⟨v,_,rfl⟩
    · have ni : D.side i ≠ some true := fun e => hi (D.left_zero hl v i e)
      have nk : D.side k ≠ some true := fun e => hk (D.left_zero hl v k e)
      have onLeft : ∀ s : Option Bool, s ≠ some true → together s (some false) := by
        rintro (_|b)
        · simp [together]
        · cases b <;> simp [together]
      by_contra sep
      cases shared_branch _ _ _ (onLeft _ ni) (onLeft _ nk) sep
    · have ni : D.side i ≠ some false := fun e => hi (D.right_zero hr v i e)
      have nk : D.side k ≠ some false := fun e => hk (D.right_zero hr v k e)
      have onRight : ∀ s : Option Bool, s ≠ some false → together s (some true) := by
        rintro (_|b)
        · simp [together]
        · cases b <;> simp [together]
      by_contra sep
      cases shared_branch _ _ _ (onRight _ ni) (onRight _ nk) sep
  rcases D.tests_side hl hr X.spectrum _ test one with le|ri
  · exact Or.inl (pull_tests gx hl T.left bl (fun _ h => sub (Or.inl h)) d hx hy le)
  · exact Or.inr (pull_tests gx hr T.right br (fun _ h => sub (Or.inr h)) d hx hy ri)

#print axioms old_danger
end E949.History
