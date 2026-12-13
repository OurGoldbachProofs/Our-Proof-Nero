import HistoryRestriction
import HistoryRoot
import HistoryRanks

/-! Finite source and target coordinate types may differ. All functions live
on the current ambient space and are zero off the active coordinates.
Trimming a state changes only the active set. -/
namespace E949.Restriction.Padding

open E949.Ranked
open scoped Classical

structure Frame (α : Type) where
  coord : Type
  finite : Fintype coord
  ht : coord → α
  pair : coord → coord → α
  closure : coord → coord → Set coord
  spectrum : Set (coord → ℚ)

structure State (α : Type) where
  data : Frame α
  live : Set data.coord

variable {α : Type} [LinearOrder α] [OrderBot α]

instance (X : Frame α) : Fintype X.coord := X.finite

def Good (X : State α) : Prop :=
  (∀ v ∈ X.data.spectrum, -v ∈ X.data.spectrum) ∧
  (∀ v ∈ X.data.spectrum, ∀ w ∈ X.data.spectrum, v + w ∉ X.data.spectrum) ∧
  MidRule X.data.ht X.data.pair X.data.spectrum

def Tracks (X Y : State α) : Prop :=
  ∃ D : Set X.data.coord, D ⊆ X.live ∧ Carried D X.data.spectrum ∧ Y = ⟨X.data, D⟩

structure Branch (X Y : Frame α) (E : Set X.coord) (f : X.coord → Y.coord) : Prop where
  order : ∀ i ∈ E, ∀ j ∈ E, X.ht i ≤ X.ht j ↔ Y.ht (f i) ≤ Y.ht (f j)
  comparison : ∀ j ∈ E, ∀ D : Finset X.coord, (∀ i ∈ D, i ∈ E) →
    (rank X.ht X.pair D < X.ht j ↔ rank Y.ht Y.pair (D.image f) < Y.ht (f j))
  closure : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → ∀ k ∈ E,
    k ∈ X.closure i j ↔ f k ∈ Y.closure (f i) (f j)

theorem Branch.trim {X Y : Frame α} {E D : Set X.coord} {f : X.coord → Y.coord}
    (b : Branch X Y E f) (sub : D ⊆ E) : Branch X Y D f where
  order i hi j hj := b.order i (sub hi) j (sub hj)
  comparison j hj u hu := b.comparison j (sub hj) u (fun i hi => sub (hu i hi))
  closure i hi j hj ne k hk := b.closure i (sub hi) j (sub hj) ne k (sub hk)

def Danger (X : Frame α) (p : X.coord → ℚ) (j : X.coord) (U : Set (X.coord → ℚ)) : Prop :=
  p j ≠ 0 ∧ rank X.ht X.pair (active U) < X.ht j ∧ U.Nonempty ∧ U.Finite ∧
  (∀ u ∈ U, p + u ∈ X.spectrum) ∧ p ∉ X.spectrum ∧ p+p ∉ X.spectrum ∧
  ∃ x y a b, Mix p U x a ∧ Mix p U y b ∧ x-y ∈ X.spectrum

def Move (X Y : State α) : Prop :=
  ∃ (l r : X.data.coord → Y.data.coord)
    (left right : (X.data.coord → ℚ) → (Y.data.coord → ℚ)),
    Relabels l left ∧ Relabels r right ∧
    Branch X.data Y.data X.live l ∧ Branch X.data Y.data X.live r ∧
    Y.live = (l '' X.live) ∪ (r '' X.live) ∧
    ((CopyTable X.live l r Y.data.ht Y.data.pair Y.data.closure False ⊥ ∧
      Y.data.spectrum = (left '' X.data.spectrum) ∪ (right '' X.data.spectrum)) ∨
     ∃ p j U, Danger X.data p j U ∧ j ∈ petal X.live l r ∧
       CopyTable X.live l r Y.data.ht Y.data.pair Y.data.closure True
         (rank Y.data.ht Y.data.pair (active (left '' U))) ∧
       Y.data.spectrum = ((left '' X.data.spectrum) ∪ (right '' X.data.spectrum)) ∪
         {left p + right p, -(left p + right p)})

theorem step_simulation : Simulates (Move (α := α)) Move Good Tracks := by
  intro X small Y linked cond move
  obtain ⟨D, sub, carried, rfl⟩ := linked
  obtain ⟨l, r, left, right, hl, hr, bl, br, eq, kind⟩ := move
  let keep := (l '' D) ∪ (r '' D)
  have subset : keep ⊆ Y.live := by
    rw [eq]
    exact Set.union_subset_union (Set.image_mono sub) (Set.image_mono sub)
  refine ⟨⟨Y.data,keep⟩, ?_⟩
  have start : Good X := cond.initial
  rcases kind with ⟨table, spec⟩ | ⟨p, j, U, danger, priv, table, spec⟩
  · constructor
    · apply Relation.ReflTransGen.single
      exact ⟨l, r, left, right, hl, hr, bl.trim sub, br.trim sub, rfl,
        Or.inl ⟨table.restrict sub, spec⟩⟩
    · refine ⟨keep, subset, ?_, rfl⟩
      rw [spec]
      exact copy_support hl hr carried
  · have recover : j ∈ D ∧ Supported D p := by
      obtain ⟨hj, low, hu, _, hp, neg, _, x, y, a, b, hx, hy, hd⟩ := danger
      obtain ⟨mark, rest⟩ := support_restrict X.data.ht X.data.pair start.2.2 start.1
        start.2.1 hj low hu hp neg hx hy hd D (carried _ hd)
        (fun i hi u hu' => carried _ (hp u hu') i hi)
      exact ⟨mark, fun i hi => (rest i hi).1⟩
    constructor
    · apply Relation.ReflTransGen.single
      exact ⟨l, r, left, right, hl, hr, bl.trim sub, br.trim sub, rfl,
        Or.inr ⟨p, j, U, danger, ⟨recover.1, priv.2⟩, table.restrict sub, spec⟩⟩
    · refine ⟨keep, subset, ?_, rfl⟩
      rw [spec]
      exact insert_support hl hr carried recover.2

/-- Extra coordinates may participate in later root choices. Restrict each
future copy to the images of the originally retained coordinates. -/
theorem add_unused (X : Frame α) {D E : Set X.coord} (sub : D ⊆ E)
    (carried : Carried D X.spectrum)
    (small : Condition Move Good (⟨X,D⟩ : State α)) :
    Condition Move Good (⟨X,E⟩ : State α) := by
  refine step_simulation.liftCondition (b := (⟨X,D⟩ : State α)) ?_
    (show Tracks (⟨X,E⟩ : State α) ⟨X,D⟩ from ⟨D, sub, carried, rfl⟩) small
  intro a b tracked good
  obtain ⟨_, _, _, rfl⟩ := tracked
  exact good

#print axioms step_simulation
#print axioms add_unused

end E949.Restriction.Padding

