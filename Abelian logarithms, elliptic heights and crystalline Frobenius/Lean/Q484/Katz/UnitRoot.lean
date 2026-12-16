import Q484.Crystal.Orbit
import Q484.Crystal.KatzAssembly
import Q484.Katz.Line

namespace Q484.Katz
open Q484.Crystal MvPolynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
    [CharZero F] [CharZero K]

/-- Mohajer (7.1) in the ordered basis (ω, -Xω), evaluated on a generator
of the unit-root line. -/
noncomputable def unitValue (v : Fin 2 → K) : K := 12 * (v 0 / v 1)

theorem unitValue_smul (v : Fin 2 → K) {c : K} (hc : c ≠ 0) :
    unitValue (c • v) = unitValue v := by
  simp only [unitValue, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

theorem unit_pair {M : Matrix (Fin 2) (Fin 2) K} (gen : KatzOrbit F M)
    (a : Fin 2 → F) (hne : a 0 ≠ a 1)
    (roots : ∀ i, (algebraMap F K (a i)) ^ 2 - M.trace * algebraMap F K (a i) + M.det = 0)
    {v : Fin 2 → K} (hv : v ≠ 0) (unit : M.mulVec v = algebraMap F K (a 0) • v) :
    v 1 ≠ 0 ∧ Transcendental ℚ (unitValue v) ∧
      ∃ x : Fin 2 → K, x 0 = v 0 / v 1 ∧ AlgebraicIndependent F x ∧
        ∀ i, KatzEigen M (algebraMap F K (a i)) (x i) := by
  obtain ⟨h1, _, e⟩ := katz_normalize gen hv unit
  let x := fun i => (algebraMap F K (a i) - M 1 1) / M 1 0
  have eigen : ∀ i, KatzEigen M (algebraMap F K (a i)) (x i) :=
    fun i => katz_eigen_of_root gen (roots i)
  refine ⟨h1, katz_value_of_orbit gen a hne x eigen ?_, x, e.symm,
    katz_independent gen a hne, eigen⟩
  exact congrArg (fun t => 12 * t) e.symm

end Q484.Katz
