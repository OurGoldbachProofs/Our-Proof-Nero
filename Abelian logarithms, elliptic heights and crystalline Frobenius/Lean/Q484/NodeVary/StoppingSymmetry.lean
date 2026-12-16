import Q484.General.Selection
import Q484.Main.StopSpace

namespace Q484.NodeVary
open Q484.Stopping
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The initial rows for the arbitrary pure tensor in §4.2. Their
coefficient bound is supplied by Q484.Main.symmetric_form_bound. -/
theorem tensor_symmetry_zero (k : ℕ) (w : ι → ℂ) :
    ∀ f ∈ symmetryForms ι k, integralForm ℂ f (fun x => ∏ i, w (x i)) = 0 := by
  intro f hf
  have h0 := pure_symmetric ℂ k 0 0 0 w
  exact (equationSpace_iff _ _ _).mp h0 f (Or.inl hf)

/-- At every stage, including the selected one, the equation space is
contained in the permutation invariants over either base field. -/
theorem stage_tensor_symmetric (K : Type) [Field K] (k : ℕ) (w : ι → ℂ)
    (d : ℕ) (size : ℕ → ℕ) (H : ℕ → ℕ → ℤ) (n j : ℕ)
    {v : (Fin k → ι) → K}
    (hv : v ∈ equationSpace K (Q484.General.stageSystem
      (fun x => ∏ i, w (x i)) (symmetryForms ι k) d size H n j)) :
    ∀ x : Fin k → ι, ∀ σ : Equiv.Perm (Fin k), v x = v (x ∘ σ) := by
  intro x σ
  have he := (equationSpace_iff _ _ _).mp hv
    (Pi.single x 1 - Pi.single (x ∘ σ) 1) (Or.inl ⟨x, σ, rfl⟩)
  rwa [equality_form, sub_eq_zero] at he

#print axioms tensor_symmetry_zero
#print axioms stage_tensor_symmetric

end Q484.NodeVary
