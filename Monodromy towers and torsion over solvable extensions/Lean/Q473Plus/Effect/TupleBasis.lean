import Q473Plus.Effect.RefinedTwists
namespace Q473Plus.Effect
variable {K S J : Type} [Field K] [Field S] [Algebra K S]
    (A : J → Subalgebra K S) (h t : J → Sˣ) {n : ℕ}

theorem tuple_span (d : ℤ × ℤ) (P : Fin n → S × (∀ j, A j))
    (mem : ∀ i, P i ∈ tupleSpace A h t d)
    (span : chartSpace A h t d = Submodule.span K (Set.range (fun i => (P i).1))) :
    tupleSpace A h t d = Submodule.span K (Set.range P) := by
  have le : Submodule.span K (Set.range P) ≤ tupleSpace A h t d :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact mem i)
  refine le_antisymm (fun x hx => ?_) le
  let g := AlgHom.fst K S (∀ j, A j)
  have e : g x ∈ (Submodule.span K (Set.range P)).map g.toLinearMap := by
    rw [Submodule.map_span,← Set.range_comp]
    change x.1 ∈ Submodule.span K (Set.range (fun i => (P i).1))
    rw [← span,← tuple_generic]
    exact ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he⟩ := e
  exact (tuple_injective A h t d (le hy) hx he) ▸ hy

theorem tuple_linear_inj (d : ℤ × ℤ) (P : Fin n → S × (∀ j, A j))
    (span : tupleSpace A h t d = Submodule.span K (Set.range P))
    (ind : LinearIndependent K P) :
    Function.Injective ((AlgHom.fst K S (∀ j, A j)).toLinearMap.comp
      (Fintype.linearCombination K P)) := by
  have mem (x) : Fintype.linearCombination K P x ∈ tupleSpace A h t d := by
    rw [span,← Fintype.range_linearCombination]
    exact LinearMap.mem_range_self _ _
  intro x y e
  exact (linearIndependent_iff_injective_fintypeLinearCombination.mp ind)
    (tuple_injective A h t d (mem x) (mem y) e)
end Q473Plus.Effect
