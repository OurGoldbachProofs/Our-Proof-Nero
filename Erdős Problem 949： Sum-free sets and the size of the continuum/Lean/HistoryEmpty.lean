import HistoryPadding

namespace E949.Restriction.Padding

open E949.Ranked Relation
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α] {X Y : State α}

theorem Danger.carried {p j U} (danger : Danger X.data p j U)
    (good : Good X) (saved : Carried X.live X.data.spectrum) :
    j ∈ X.live ∧ Supported X.live p ∧ Carried X.live U := by
  obtain ⟨hj, low, hu, _, hp, neg, _, x, y, a, b, hx, hy, hd⟩ := danger
  obtain ⟨mark, rest⟩ := support_restrict X.data.ht X.data.pair good.2.2 good.1
    good.2.1 hj low hu hp neg hx hy hd X.live (saved _ hd)
    (fun i hi u hu' => saved _ (hp u hu') i hi)
  exact ⟨mark, fun i hi => (rest i hi).1, fun u hu' i hi => (rest i hi).2 u hu'⟩

theorem carried_next (good : Good X) (saved : Carried X.live X.data.spectrum)
    (move : Move X Y) : Carried Y.live Y.data.spectrum := by
  obtain ⟨l,r,left,right,hl,hr,_,_,eq,kind⟩ := move
  rw [eq]
  rcases kind with ⟨_,spec⟩ | ⟨p,j,U,danger,_,_,spec⟩
  · rw [spec]
    exact copy_support hl hr saved
  · rw [spec]
    exact insert_support hl hr saved (danger.carried good saved).2.1

theorem carried_after (cond : Condition Move Good X)
    (saved : Carried X.live X.data.spectrum) (path : ReflTransGen Move X Y) :
    Carried Y.live Y.data.spectrum := by
  induction path with
  | refl => exact saved
  | tail prev move ih => exact carried_next (cond prev) ih move

theorem same_offsets {p j U} (danger : Danger X.data p j U)
    (good : Good X) (saved : Carried X.live X.data.spectrum)
    {l r : X.data.coord → Y.data.coord}
    {left right : (X.data.coord → ℚ) → (Y.data.coord → ℚ)}
    (hl : Relabels l left) (hr : Relabels r right)
    (table : CopyTable X.live l r Y.data.ht Y.data.pair Y.data.closure True
      (rank Y.data.ht Y.data.pair (active (left '' U)))) :
    ∀ u ∈ U, left u = right u := by
  intro u hu
  apply same_on_root (D := X.live) hl hr
  intro i outside
  by_contra hi
  have keep : i ∈ X.live := by
    by_contra lost
    exact hi ((danger.carried good saved).2.2 u hu i lost)
  have active_left : l i ∈ active (left '' U) := by
    refine mem_active.mpr ⟨left u, ⟨u,hu,rfl⟩, ?_⟩
    rwa [hl.1]
  exact outside ⟨keep, table.low trivial i keep
    (ht_le_rank Y.data.ht Y.data.pair active_left)⟩

theorem empty_after (empty : X.data.spectrum = ∅) (path : ReflTransGen Move X Y) :
    Y.data.spectrum = ∅ := by
  induction path with
  | refl => exact empty
  | tail _ move ih =>
    obtain ⟨_,_,_,_,_,_,_,_,_,kind⟩ := move
    rcases kind with ⟨_,spec⟩ | ⟨p,j,U,danger,_,_,_⟩
    · rw [spec, ih]
      simp
    · obtain ⟨_,_,⟨u,hu⟩,_,hp,_⟩ := danger
      have impossible := hp u hu
      rw [ih] at impossible
      exact False.elim impossible

theorem empty_condition (empty : X.data.spectrum = ∅) : Condition Move Good X := by
  intro Y path
  unfold Good MidRule
  simp [empty_after empty path]

#print axioms carried_after
#print axioms same_offsets
#print axioms empty_condition
end E949.Restriction.Padding
