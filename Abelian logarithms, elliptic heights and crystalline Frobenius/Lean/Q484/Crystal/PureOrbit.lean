import Q484.Crystal.Frame
import Q484.Crystal.Pure
import Q484.Crystal.ShearDegree
import Q484.Crystal.TensorAction

namespace Q484.Crystal

variable {ι κ : Type*} [Fintype (Col ι κ)]

noncomputable def unmarkedColumns (U V : Matrix (Fin 2) (Fin 2) ℂ) : Col ι κ → ℂ
  | .scalar => V.det
  | .log _ _ => 0
  | .center _ => 0
  | .moving a b => U a b
  | .fixed a b => V a b

theorem transport_unmarked (U V B : Matrix (Fin 2) (Fin 2) ℂ)
    (he : V.det = U.det) (hu : U.det ≠ 0) (hb : B.det = 1) :
    (pureColMatrix (V * B * U⁻¹)).mulVec (unmarkedColumns (ι := ι) (κ := κ) U V) =
      rawFrame V B 0 := by
  funext i
  cases i with
  | moving a b =>
    rw [pureColMatrix_moving]
    exact congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N a b)
      (pureTransport V U B he hu hb).2
  | log i a =>
    rw [pureColMatrix_unchanged _ _ _ (by intros; simp)]
    fin_cases a <;> simp [unmarkedColumns, rawFrame]
  | _ =>
    rw [pureColMatrix_unchanged _ _ _ (by intros; simp)]
    simp [unmarkedColumns, rawFrame]

/-- A fixed finite set of small integer tuples suffices simultaneously for
every subspace, and for every pair of period matrices of the same determinant. -/
theorem fixed_pure_tests (ι κ : Type*) [Fintype (Col ι κ)] (k : ℕ) :
    ∃ s : Finset (Fin 5 → ℤ),
      ∀ W : Submodule ℂ ((Fin k → Col ι κ) → ℂ),
      (∀ b ∈ s, ∀ x ∈ W, tensorOp k (shearColMatrix (fun i => (b i : ℂ))) x ∈ W) →
      ∀ U V B : Matrix (Fin 2) (Fin 2) ℂ, V.det = U.det → U.det ≠ 0 → B.det = 1 →
        ∀ x ∈ W, tensorOp k (pureColMatrix (V * B * U⁻¹)) x ∈ W := by
  obtain ⟨s, hs⟩ := finite_tensor_tests (Col ι κ) k
  refine ⟨s, ?_⟩
  intro W h U V B he hu hb
  exact hs W pureColMatrix (shearColMatrix_degree ℂ) h _ (pureTransport V U B he hu hb).1

end Q484.Crystal
