import Q484.FourierCut.GridLift

namespace Q484.FourierCut
open Q484.Readout Q484.Main

theorem gridComplexLift_surjective {I V : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] (e : (I → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (I → ℂ))
    (u : V) {k : ℕ} (r : Fin k) (j : Option I) :
    Function.Surjective (gridComplexLift e t u r j) := by
  intro y
  let read : Letter I → ℂ
    | .inl _ => 0
    | .inr (.inl i) => e.symm (t.symm y) i
    | .inr (.inr (i,_)) => e.symm (t.symm y) i
  refine ⟨fun l => read ((Fintype.equivFin (Fin k × Letter I)).symm l).2, ?_⟩
  cases j with
  | none =>
    rw [gridComplexLift_none, periodMatrix_apply]
    simp [read]
  | some j =>
    rw [gridComplexLift_some, periodMatrix_apply]
    simp [read]

end Q484.FourierCut
