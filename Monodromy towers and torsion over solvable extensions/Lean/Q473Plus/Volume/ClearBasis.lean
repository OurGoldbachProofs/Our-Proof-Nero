import Mathlib

namespace Q473Plus.Volume

variable {R K M V : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (f : M →ₗ[R] V) [IsLocalizedModule (nonZeroDivisors R) f]

/-- On a finite affine chart, clear all entries of a generic basis and
of its dual on an entire finite module, using two fixed denominators. -/
theorem clear_basis {d : ℕ} (b : Module.Basis (Fin d) K V) :
    ∃ a c : nonZeroDivisors R,
      (∀ i, a.val • b i ∈ LinearMap.range f) ∧
      (∀ x : M, ∀ i, IsLocalization.IsInteger R (c.val • b.equivFun (f x) i)) := by
  classical
  obtain ⟨a, ha⟩ := IsLocalizedModule.exist_integer_multiples_of_finite
    (nonZeroDivisors R) f (fun i => b i)
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := R) (M := M))
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) (fun j : ↥s × Fin d => b.equivFun (f j.1.val) j.2)
  refine ⟨a, c, ha, ?_⟩
  intro x i
  have hx : x ∈ Submodule.span R (s : Set M) := by rw [hs]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact hc (⟨y, hy⟩, i)
  | zero =>
    simp only [map_zero, Pi.zero_apply, smul_zero]
    exact IsLocalization.isInteger_zero
  | add y z _ _ hy hz =>
    rw [map_add, map_add, Pi.add_apply, smul_add]
    exact IsLocalization.isInteger_add hy hz
  | smul r y _ hy =>
    rw [map_smul, ← IsScalarTower.algebraMap_smul K r (f y), map_smul, Pi.smul_apply,
      IsScalarTower.algebraMap_smul, smul_comm]
    exact IsLocalization.isInteger_smul hy

end Q473Plus.Volume
