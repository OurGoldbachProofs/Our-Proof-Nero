import HistoryMirror

namespace E949.External
open scoped Classical
variable {ι α I : Type} [LinearOrder α] [OrderBot α]
    {K : Data ι α} {R : Set ι} {P : I → Piece ι}

/-- The pairwise closure of the root is countable even when the
diagonal entries of the closure table are arbitrary. -/
def shadow (K : Data ι α) (R : Set ι) : Set ι :=
  ⋃ i : ↥R, ⋃ j : ↥R, {x | i.val ≠ j.val ∧ x ∈ K.closure i.val j.val}

theorem countable_shadow (fin : R.Finite)
    (small : ∀ i j, i ≠ j → (K.closure i j).Countable) :
    (shadow K R).Countable := by
  letI : Fintype ↥R := fin.fintype
  apply Set.countable_iUnion
  intro i
  apply Set.countable_iUnion
  intro j
  by_cases eq : i.val = j.val
  · simp [eq]
  · exact (small _ _ eq).mono (fun _ h => h.2)

def dirty (K : Data ι α) (R : Set ι) (P : I → Piece ι) : Set I :=
  {i | ∃ x ∈ shadow K R, x ∈ (P i).coords ∧ x ∉ R}

theorem countable_dirty (fin : R.Finite)
    (small : ∀ i j, i ≠ j → (K.closure i j).Countable)
    (delta : ∀ i j, i ≠ j → (P i).coords ∩ (P j).coords = R) :
    (dirty K R P).Countable := by
  have cs := countable_shadow fin small
  haveI : Countable ↥(shadow K R) := cs.to_subtype
  let fiber := fun x : ↥(shadow K R) => {i : I | x.val ∈ (P i).coords ∧ x.val ∉ R}
  have single : ∀ x, (fiber x).Subsingleton := by
    intro x i hi j hj
    by_contra ne
    exact hi.2 ((congrArg (fun B : Set ι => x.val ∈ B) (delta i j ne)).mp ⟨hi.1,hj.1⟩)
  apply (Set.countable_iUnion (fun x => (single x).countable)).mono
  rintro i ⟨x,hx,hi⟩
  exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hi⟩

theorem clear_of_clean (delta : ∀ i j, i ≠ j → (P i).coords ∩ (P j).coords = R)
    {i j : I} (ne : i ≠ j) (hi : i ∉ dirty K R P) (hj : j ∉ dirty K R P) :
    Clear K (P i) (P j) := by
  unfold Clear
  rw [delta i j ne]
  intro a ha b hb diff x hx hxF
  have mem : x ∈ shadow K R :=
    Set.mem_iUnion.mpr ⟨⟨a,ha⟩,Set.mem_iUnion.mpr ⟨⟨b,hb⟩,diff,hxF⟩⟩
  by_contra bad
  rcases hx with h|h
  · exact hi ⟨x,mem,h,bad⟩
  · exact hj ⟨x,mem,h,bad⟩

#print axioms countable_dirty
#print axioms clear_of_clean
end E949.External

