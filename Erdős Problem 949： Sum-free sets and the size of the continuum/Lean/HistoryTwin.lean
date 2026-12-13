import HistoryCopy
import HistoryRoot

namespace E949.History
open E949.Restriction

variable {ι ν α : Type} [LinearOrder α] {l r : ι → ν}
  {h : ν → α} {rk : ν → ν → α} {F : ν → ν → Set ν}
  {strong : Prop} {level : α}

/-- A data-free interface to the fold and the two petals. We always
    construct the fold from the two injections, never assume its existence. -/
structure Twin (l r : ι → ν) where
  fold : ν → ι
  side : ν → Option Bool
  left : ∀ i, fold (l i) = i
  right : ∀ i, fold (r i) = i
  ls : ∀ i, together (side (l i)) (some false)
  rs : ∀ i, together (side (r i)) (some true)
  onL : ∀ a, together (side a) (some false) → l (fold a) = a
  onR : ∀ a, together (side a) (some true) → r (fold a) = a

theorem twin_exists
    (T : CopyTable Set.univ l r h rk F strong level)
    (both : ∀ a, a ∈ Set.range l ∨ a ∈ Set.range r) : Nonempty (Twin l r) := by
  classical
  have all : ∀ a, ∃ i, l i = a ∨ r i = a := by
    intro a
    rcases both a with ⟨i,hi⟩|⟨i,hi⟩
    · exact ⟨i,Or.inl hi⟩
    · exact ⟨i,Or.inr hi⟩
  choose f hf using all
  have fl : ∀ i, f (l i) = i := by
    intro i
    rcases hf (l i) with e|e
    · exact T.left (Set.mem_univ _) (Set.mem_univ _) e
    · exact (T.overlap i (Set.mem_univ _) _ (Set.mem_univ _) e.symm).symm
  have fr : ∀ i, f (r i) = i := by
    intro i
    rcases hf (r i) with e|e
    · exact T.overlap _ (Set.mem_univ _) i (Set.mem_univ _) e
    · exact T.right (Set.mem_univ _) (Set.mem_univ _) e
  let side : ν → Option Bool := fun a =>
    if l (f a) = a then (if r (f a) = a then none else some false) else some true
  refine ⟨⟨f,side,fl,fr,?_,?_,?_,?_⟩⟩
  · intro i
    by_cases e : r i = l i <;> simp [side,fl,together,e]
  · intro i
    by_cases e : l i = r i
    · simp [side,fr,together,e]
    · simp [side,fr,together,e]
  · intro a ha
    by_contra hn
    simp [side,hn,together] at ha
  · intro a ha
    by_contra hn
    have he := (hf a).resolve_right hn
    simp [side,he,hn,together] at ha

namespace Twin
variable (D : Twin l r)

theorem cover (a : ν) : l (D.fold a) = a ∨ r (D.fold a) = a := by
  cases hs : D.side a with
  | none => exact Or.inl (D.onL a (Or.inl hs))
  | some b =>
    cases b with
    | false => exact Or.inl (D.onL a (Or.inr (Or.inr hs)))
    | true => exact Or.inr (D.onR a (Or.inr (Or.inr hs)))

theorem injective (a b : ν) (ab : together (D.side a) (D.side b))
    (e : D.fold a = D.fold b) : a = b := by
  obtain ⟨s,ha,hb,_⟩ := choose_branch _ _ none ab (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  cases s with
  | false => exact (D.onL _ ha).symm.trans ((congrArg l e).trans (D.onL _ hb))
  | true => exact (D.onR _ ha).symm.trans ((congrArg r e).trans (D.onR _ hb))
theorem equal_height (T : CopyTable Set.univ l r h rk F strong level) (hs : strong)
    (s : Bool) (a : ν) : ∃ a', together (D.side a') (some s) ∧ D.fold a' = D.fold a ∧ h a' = h a := by
  have he := T.same hs (D.fold a) (Set.mem_univ _)
  have hl : h (l (D.fold a)) = h a := by
    rcases D.cover a with e|e
    · exact congrArg h e
    · exact he.trans (congrArg h e)
  cases s with
  | false => exact ⟨_,D.ls (D.fold a),D.left _,hl⟩
  | true => exact ⟨_,D.rs (D.fold a),D.right _,he.symm.trans hl⟩

end Twin
#print axioms twin_exists
#print axioms Twin.injective
#print axioms Twin.equal_height
end E949.History

