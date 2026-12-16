import Mathlib

namespace Q484.Mixed

/-- One finite field of definition works for the tuple in every larger layer. -/
theorem toricField (E K : Type) [Field E] [Field K] [Algebra E K]
    [Algebra.IsAlgebraic E K] {T : Type} [Fintype T] (a : T → Kˣ) :
    ∃ I : IntermediateField E K, FiniteDimensional E I ∧
      ∀ D : IntermediateField E K, I ≤ D →
        ∃ b : T → Dˣ, ∀ i, algebraMap D K (b i : D) = (a i : K) := by
  let s := Set.range (fun i => (a i : K))
  let : Finite s := (Set.finite_range (fun i => (a i : K))).to_subtype
  refine ⟨IntermediateField.adjoin E s, ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := E) x).isIntegral
  · intro D hD
    have hs : s ⊆ D := (IntermediateField.subset_adjoin E s).trans hD
    let x : T → D := fun i => ⟨(a i : K), hs ⟨i, rfl⟩⟩
    have hx : ∀ i, x i ≠ 0 := fun i h =>
      (a i).ne_zero (congrArg (fun y : D => (y : K)) h)
    exact ⟨fun i => Units.mk0 (x i) (hx i), fun _ => rfl⟩

end Q484.Mixed
