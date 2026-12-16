import Mathlib

namespace Q484.AddSection
open NumberField Filter

variable {K I D : Type*} [Field K] [NumberField K] [Finite I] [Finite D]

/-- A common archimedean bound for the coordinates of the base points. -/
theorem baseComplexBound (r : I → D → K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ [Algebra K ℂ] (i : I) (d : D),
      ‖algebraMap K ℂ (r i d)‖ ≤ C := by
  let f := fun t : (K →ₐ[ℚ] ℂ) × I × D => ‖t.1 (r t.2.1 t.2.2)‖
  obtain ⟨C, hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro alg i d
  exact le_max_of_le_right (hC (Set.mem_range_self ((algebraMap K ℂ).toRatAlgHom, i, d)))

/-- The finite-place bound equals one away from a finite set of places. -/
theorem baseFiniteBound (r : I → D → K) :
    ∃ B : FinitePlace K → ℝ, (∀ v, 1 ≤ B v) ∧ (∀ᶠ v in cofinite, B v = 1) ∧
      ∀ v i d, v (r i d) ≤ B v := by
  classical
  have h (v : FinitePlace K) : ∃ C : ℝ, 1 ≤ C ∧ ∀ i d, v (r i d) ≤ C := by
    obtain ⟨C, hC⟩ := (Set.finite_range (fun t : I × D => v (r t.1 t.2))).bddAbove
    exact ⟨max 1 C, le_max_left _ _, fun i d =>
      le_max_of_le_right (hC (Set.mem_range_self (i, d)))⟩
  choose C hC hc using h
  have hu : ∀ᶠ v : FinitePlace K in cofinite, ∀ i d, v (r i d) ≤ 1 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro d
    by_cases hz : r i d = 0
    · exact Eventually.of_forall fun v => by simp [hz]
    · exact (show ∀ᶠ v : FinitePlace K in cofinite, v (r i d) = 1 from
        FinitePlace.hasFiniteMulSupport hz).mono fun _ hv => hv.le
  refine ⟨fun v => if ∀ i d, v (r i d) ≤ 1 then 1 else C v, ?_, ?_, ?_⟩
  · intro v
    dsimp only
    split
    · exact le_rfl
    · exact hC v
  · exact hu.mono fun v hv => ite_eq_left hv
  · intro v i d
    dsimp only
    split
    · exact ‹∀ i d, v (r i d) ≤ 1› i d
    · exact hc v i d

end Q484.AddSection
