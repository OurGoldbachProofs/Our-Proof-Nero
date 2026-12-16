import Mathlib

namespace Q473Plus.Exact
open Module Filter Topology
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℚ_[p] A] [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]
    [FiniteDimensional ℚ_[p] A]

theorem standardLattice :
    ∃ M : Submodule ℤ_[p] A, M.FG ∧ (M : Set A) ∈ 𝓝 (0 : A) := by
  classical
  let b := Module.finBasis ℚ_[p] A
  let M := Submodule.span ℤ_[p] (Set.range b)
  refine ⟨M,Submodule.fg_span (Set.finite_range b),?_⟩
  have small (i : Fin (finrank ℚ_[p] A)) : ∀ᶠ x in 𝓝 (0 : A), ‖b.repr x i‖ ≤ 1 := by
    have c : Continuous (b.coord i) := (b.coord i).continuous_of_finiteDimensional
    have h := c.norm.tendsto (0 : A)
    rw [map_zero,norm_zero] at h
    exact (h.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hx => le_of_lt hx
  filter_upwards [eventually_all.mpr small] with x hx
  have each (i : Fin (finrank ℚ_[p] A)) : b.repr x i • b i ∈ M := by
    let u : ℤ_[p] := ⟨b.repr x i,hx i⟩
    have h := M.smul_mem u (show b i ∈ M from Submodule.subset_span ⟨i,rfl⟩)
    rw [← IsScalarTower.algebraMap_smul ℚ_[p] u (b i)] at h
    exact h
  have h : (∑ i, b.repr x i • b i) ∈ M := M.sum_mem (fun i _ => each i)
  rw [b.sum_repr] at h
  exact h

end Q473Plus.Exact
