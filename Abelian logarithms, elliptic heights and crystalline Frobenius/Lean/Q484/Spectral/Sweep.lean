import Mathlib

namespace Q484.Spectral

/-- Appendix B, lines 5160–5162. A projection separates the neighbors
of a check whenever its distinguished direction is strictly largest. -/
theorem sweep_neighbor {L : Type*} [AddCommGroup L] (projection : L →+ ℝ)
    (y e star : L) (h : projection e < projection star) :
    projection (y - star) < projection (y - e) := by
  rw [map_sub, map_sub]
  exact sub_lt_sub_left h _

/-- Count cells strictly above a given cell. Ties never contribute. -/
theorem sweep_wellFounded {I : Type*} [Finite I] (score : I → ℝ) :
    WellFounded (fun j i => score i < score j) := by
  classical
  letI := Fintype.ofFinite I
  let above := fun i => Finset.univ.filter (fun j => score i < score j)
  refine Subrelation.wf ?_ (measure (fun i => (above i).card)).wf
  intro j i hij
  apply Finset.card_lt_card
  constructor
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hij (Finset.mem_filter.mp hk).2⟩
  · intro h
    exact lt_irrefl (score j) (Finset.mem_filter.mp
      (h (show j ∈ above i from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))).2

/-- Appendix B, lines 5162–5164. Fix the boundary word and the signed
permutations inside the local rules. Each rule may ignore any unused
higher cells. The state type can vary with the cell. -/
theorem sweep_unique {I : Type*} [Finite I] (score : I → ℝ) (State : I → Type*)
    (rule : (i : I) → ((j : I) → score i < score j → State j) → State i) :
    ∃! word : (i : I) → State i, ∀ i, word i = rule i (fun j _ => word j) := by
  let wf := sweep_wellFounded score
  let word := wf.fix (C := State) rule
  have eqn : ∀ i, word i = rule i (fun j _ => word j) :=
    fun i => WellFounded.fix_eq wf rule i
  refine ⟨word, eqn, ?_⟩
  intro other h
  funext i
  induction i using wf.induction with
  | h i ih =>
    rw [h i, eqn i]
    exact congrArg (rule i) (funext fun j => funext fun hj => ih j hj)

end Q484.Spectral
