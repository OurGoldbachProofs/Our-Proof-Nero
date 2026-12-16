import Mathlib

namespace Q484.Mixed

open IntermediateField

/-- Enlarge any previously chosen finite layer to a finite normal layer
containing the marked units and every root of unity of the given level. -/
theorem exists_normal_roots (K : Type) {L T : Type} [Field K] [Field L]
    [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L] [Finite T]
    (a : T → Lˣ) (N : ℕ) (hN : 0 < N)
    (E : IntermediateField K L) [FiniteDimensional K E] :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧ Normal K F ∧ E ≤ F ∧
      (∀ i, (a i : L) ∈ F) ∧
      (∀ z : Lˣ, z ^ N = 1 → ∃ u : Fˣ, Units.map (algebraMap F L).toMonoidHom u = z) := by
  let : NeZero N := ⟨hN.ne'⟩
  let s := Set.range (fun i => (a i : L)) ∪ Set.range (fun z : rootsOfUnity N L => (z.val : L))
  have hs : s.Finite := (Set.finite_range _).union (Set.finite_range _)
  let : Finite s := hs.to_subtype
  have : FiniteDimensional K (IntermediateField.adjoin K s) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  let D := E ⊔ IntermediateField.adjoin K s
  let F := normalClosure K D L
  have hD : D ≤ F := le_normalClosure D
  have hsub : s ⊆ F := (IntermediateField.subset_adjoin K s).trans
    (show IntermediateField.adjoin K s ≤ F from le_sup_right.trans hD)
  have : Normal K L := normal_iff.mpr fun x =>
    ⟨(Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral, IsAlgClosed.splits _⟩
  refine ⟨F, inferInstance, inferInstance, le_sup_left.trans hD, ?_, ?_⟩
  · exact fun i => hsub (Or.inl ⟨i, rfl⟩)
  · intro z hz
    have hm : (z : L) ∈ F := hsub (Or.inr ⟨⟨z, hz⟩, rfl⟩)
    let x : F := ⟨(z : L), hm⟩
    have hx : x ≠ 0 := fun h => z.ne_zero (congrArg (fun y : F => (y : L)) h)
    refine ⟨Units.mk0 x hx, ?_⟩
    apply Units.ext
    rfl

end Q484.Mixed
