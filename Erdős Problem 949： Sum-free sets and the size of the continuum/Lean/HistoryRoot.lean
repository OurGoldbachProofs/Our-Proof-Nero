import HistorySupport

/-! Retain the same subset of source coordinates in both copies.
The root of the restricted copy is exactly the retained part of the root.
All comparisons are in the ambient ordinal table. -/

namespace E949.Restriction

variable {ι κ α : Type} [LinearOrder α] {D E : Set ι} {l r : ι → κ}
  {h : κ → α} {rank : κ → κ → α} {F : κ → κ → Set κ}
  {strong : Prop} {level : α}

def root (E : Set ι) (l r : ι → κ) : Set ι := {i | i ∈ E ∧ l i = r i}

def petal (E : Set ι) (l r : ι → κ) : Set ι := {i | i ∈ E ∧ l i ≠ r i}

/-- Common restrictions for copies I and II. For II, strong is true and
level is the rank of the offset family in the ambient left copy. -/
structure CopyTable (E : Set ι) (l r : ι → κ) (h : κ → α) (rank : κ → κ → α)
    (F : κ → κ → Set κ) (strong : Prop) (level : α) : Prop where
  left : Set.InjOn l E
  right : Set.InjOn r E
  overlap : ∀ i ∈ E, ∀ j ∈ E, l i = r j → i = j
  avoid : ∀ i ∈ root E l r, ∀ j ∈ root E l r, i ≠ j →
    ∀ k ∈ petal E l r, l k ∉ F (l i) (l j) ∧ r k ∉ F (l i) (l j)
  cross : ∀ i ∈ petal E l r, ∀ j ∈ petal E l r,
    ∀ k ∈ E, (strong ∨ l k = r k) →
      h (l k) ≤ rank (l i) (r j) ∧ h (r k) ≤ rank (l i) (r j)
  same : strong → ∀ i ∈ E, h (l i) = h (r i)
  low : strong → ∀ i ∈ E, h (l i) ≤ level → l i = r i

theorem CopyTable.restrict (T : CopyTable E l r h rank F strong level)
    (sub : D ⊆ E) : CopyTable D l r h rank F strong level := by
  have common : root D l r ⊆ root E l r := fun _ hi => ⟨sub hi.1,hi.2⟩
  have priv : petal D l r ⊆ petal E l r := fun _ hi => ⟨sub hi.1,hi.2⟩
  exact {
    left := T.left.mono sub
    right := T.right.mono sub
    overlap := fun i hi j hj => T.overlap i (sub hi) j (sub hj)
    avoid := fun i hi j hj ne k hk => T.avoid i (common hi) j (common hj) ne k (priv hk)
    cross := fun i hi j hj k hk => T.cross i (priv hi) j (priv hj) k (sub hk)
    same := fun hstrong i hi => T.same hstrong i (sub hi)
    low := fun hstrong i hi => T.low hstrong i (sub hi) }

theorem CopyTable.common_image (T : CopyTable E l r h rank F strong level) :
    l '' E ∩ r '' E = l '' root E l r := by
  ext z
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,⟨j,hj,e⟩⟩
    have eq := T.overlap i hi j hj e.symm
    subst j
    exact ⟨i,⟨hi,e.symm⟩,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi.1,rfl⟩,⟨i,hi.1,hi.2.symm⟩⟩

theorem CopyTable.restrict_second (T : CopyTable E l r h rank F True level)
    (sub : D ⊆ E) {j : ι} (mark : j ∈ D) (priv : l j ≠ r j)
    {U : Set (ι → ℚ)} (kept : Carried D U)
    (low : ∀ u ∈ U, ∀ i, u i ≠ 0 → h (l i) ≤ level) :
    CopyTable D l r h rank F True level ∧ j ∈ petal D l r ∧
      Carried (root D l r) U := by
  refine ⟨T.restrict sub, ⟨mark,priv⟩, ?_⟩
  intro u hu i outside
  by_contra nonzero
  have hi : i ∈ D := by
    by_contra he
    exact nonzero (kept u hu i he)
  exact outside ⟨hi, T.low trivial i (sub hi) (low u hu i nonzero)⟩

/-- Offsets supported on the common root are unchanged by switching copies. -/
theorem same_on_root {left right : (ι → ℚ) → (κ → ℚ)}
    (hl : Relabels l left) (hr : Relabels r right)
    {u : ι → ℚ} (kept : Supported (root D l r) u) : left u = right u := by
  funext i
  by_cases active : i ∈ l '' root D l r
  · obtain ⟨j,hj,rfl⟩ := active
    rw [hl.1, hj.2, hr.1]
  · have inactive : i ∉ r '' root D l r := by
      rintro ⟨j,hj,rfl⟩
      exact active ⟨j,hj,hj.2⟩
    exact (hl.support kept i active).trans (hr.support kept i inactive).symm

#print axioms CopyTable.restrict
#print axioms CopyTable.restrict_second
#print axioms same_on_root

end E949.Restriction
