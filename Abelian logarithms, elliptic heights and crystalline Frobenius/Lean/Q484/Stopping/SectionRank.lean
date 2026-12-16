import Q484.Stopping.SectionClear
import Q484.Stopping.RationalIndex

namespace Q484.Stopping
open Q484.Main Module
variable {κ : Type} [Fintype κ]

theorem section_dimension (F : Set (κ → ℤ)) (φ : (κ → ℚ) →ₗ[ℚ] ℚ)
    (h : ∃ x ∈ equationSpace ℚ F, φ x ≠ 0) :
    finrank ℚ (equationSpace ℚ F ⊓ LinearMap.ker φ : Submodule ℚ (κ → ℚ)) <
      finrank ℚ (equationSpace ℚ F) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge inf_le_left ?_
  obtain ⟨x,hx,hn⟩ := h
  intro he
  exact hn (LinearMap.mem_ker.mp (Submodule.mem_inf.mp (he hx)).2)

theorem section_equations (φ : (κ → ℚ) →ₗ[ℚ] ℚ) :
    ∃ (g : κ → ℤ) (T : ℕ), (∀ i, (g i).natAbs ≤ T) ∧ ∀ F : Set (κ → ℤ),
      equationSpace ℚ (insert g F) = equationSpace ℚ F ⊓ LinearMap.ker φ ∧
      integralSolutions (insert g F) =
        rationalLattice (equationSpace ℚ F ⊓ LinearMap.ker φ) := by
  classical
  obtain ⟨g,m,hm,he⟩ := clear_rational_functional φ
  refine ⟨g,Finset.univ.sup (fun i => (g i).natAbs),
    fun i => Finset.le_sup (f := fun i => (g i).natAbs) (Finset.mem_univ i),?_⟩
  intro F
  have h : equationSpace ℚ (insert g F) = equationSpace ℚ F ⊓ LinearMap.ker φ := by
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker, equationSpace_iff, Set.forall_mem_insert,
      he, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, hm.ne', false_or]
    exact and_comm
  exact ⟨h, by rw [← h, rationalLattice_equations]⟩

end Q484.Stopping
