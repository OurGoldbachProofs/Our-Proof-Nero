import HistoryInitial
import HistoryExtension
import Copy

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
variable {ι ν : Type} {l r : ι → ν} {left right : (ι → ℚ) → (ν → ℚ)}

theorem Twin.left_zero (D : Twin l r) (hl : Relabels l left) (x : ι → ℚ)
    (i : ν) (hi : D.side i = some true) : left x i = 0 := by
  apply hl.2
  rintro ⟨j,rfl⟩
  have h := D.ls j
  simp [together,hi] at h

theorem Twin.right_zero (D : Twin l r) (hr : Relabels r right) (x : ι → ℚ)
    (i : ν) (hi : D.side i = some false) : right x i = 0 := by
  apply hr.2
  rintro ⟨j,rfl⟩
  have h := D.rs j
  simp [together,hi] at h

theorem Twin.agree (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    (S : Set (ι → ℚ)) (u : ν → ℚ) (root : ∀ i, D.side i ≠ none → u i = 0) :
    u ∈ left '' S ↔ u ∈ right '' S := by
  have same : pull l u = pull r u := by
    funext i
    by_cases h : l i = r i
    · exact congrArg u h
    have hl' : D.side (l i) ≠ none := by
      intro e
      have eq := D.onR (l i) (Or.inl e)
      rw [D.left] at eq
      exact h eq.symm
    have hr' : D.side (r i) ≠ none := by
      intro e
      have eq := D.onL (r i) (Or.inl e)
      rw [D.right] at eq
      exact h eq
    exact (root _ hl').trans (root _ hr').symm
  have sl : Supported (Set.range l) u := by
    intro i h
    exact root i (fun e => h ⟨_,D.onL i (Or.inl e)⟩)
  have sr : Supported (Set.range r) u := by
    intro i h
    exact root i (fun e => h ⟨_,D.onR i (Or.inl e)⟩)
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨pull r u,?_,hr.restore sr⟩
    rwa [← same,← he,hl.retract]
  · rintro ⟨x,hx,he⟩
    refine ⟨pull l u,?_,hl.restore sl⟩
    rwa [same,← he,hr.retract]

variable {α : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}

def replaceSpectrum (Y : Frame α) (T : Set (Y.coord → ℚ)) : Frame α :=
  {Y with spectrum := T}

theorem branch_good {f : X.coord → Y.coord}
    {send : (X.coord → ℚ) → (Y.coord → ℚ)}
    (good : Good (full X)) (hf : Relabels f send)
    (inj : Set.InjOn f Set.univ)
    (branch : Branch X Y Set.univ f) :
    (∀ v ∈ send '' X.spectrum, -v ∈ send '' X.spectrum) ∧
    Free (send '' X.spectrum) ∧ MidRule Y.ht Y.pair (send '' X.spectrum) := by
  let T : State α := ⟨replaceSpectrum Y (send '' X.spectrum), f '' Set.univ⟩
  have e : Extension (full X) T f send :=
    ⟨rfl,fun _ _ h => inj (Set.mem_univ _) (Set.mem_univ _) h,hf,⟨branch.order,branch.comparison,branch.closure⟩,rfl,rfl⟩
  exact e.promote good

#print axioms Twin.agree
#print axioms branch_good
end E949.History

