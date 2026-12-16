import Q473Plus.Filtered

namespace Q473Plus

/-- Select representatives from the family, without enumerating the possible
    isomorphism classes of individual finite layers. -/
theorem finiteFilteredRepresentatives {I P : Type*} [Finite P]
    {A : I → Type*} [∀ i, AddCommGroup (A i)] (F : ∀ i, ℕ → AddSubgroup (A i))
    {M : I → P → Type*} [∀ i p, AddCommGroup (M i p)]
    (G : ∀ i p, ℕ → AddSubgroup (M i p))
    (split : ∀ i, Nonempty (FilteredEquiv (F i) (productLayers (G i))))
    {D : P → Type*} [∀ p, Finite (D p)] (code : ∀ i, ∀ p, D p)
    (matchLocal : ∀ i j p, code i p = code j p →
      Nonempty (FilteredEquiv (G i p) (G j p))) :
    ∃ s : Set I, s.Finite ∧ ∀ i, ∃ j ∈ s, Nonempty (FilteredEquiv (F i) (F j)) := by
  classical
  choose rep hrep using (fun x : Set.range code => x.property)
  refine ⟨Set.range rep, Set.finite_range _, fun i => ?_⟩
  let x : Set.range code := ⟨code i, i, rfl⟩
  refine ⟨rep x, ⟨x, rfl⟩, ?_⟩
  have he : code (rep x) = code i := hrep x
  let e := productEquiv (fun p => Classical.choice
    (matchLocal i (rep x) p (congrFun he.symm p)))
  exact ⟨((Classical.choice (split i)).trans e).trans
    (Classical.choice (split (rep x))).symm⟩

end Q473Plus
