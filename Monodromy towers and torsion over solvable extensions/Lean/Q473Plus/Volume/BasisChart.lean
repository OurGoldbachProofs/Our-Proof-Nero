import Q473Plus.Volume.ClearBasis

namespace Q473Plus.Volume

variable {R K M V : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (f : M →ₗ[R] V) [IsLocalizedModule (nonZeroDivisors R) f]

/-- All tensor powers are covered by the same choice of denominator:
the scalar w is the local change from the rational frame to the
chosen regular frame of that tensor power. -/
theorem uniform_chart_denominator {d : ℕ} (b : Module.Basis (Fin d) K V) :
    ∃ a : nonZeroDivisors R, ∀ h : R, a.val ∣ h → ∀ w : K,
      (∀ i (x : K), (∃ r : R, w * x = algebraMap R K (h * r)) →
        w • (x • b i) ∈ LinearMap.range f) ∧
      (∀ x : V, w • x ∈ LinearMap.range f → ∀ i,
        IsLocalization.IsInteger R (h • (w * b.equivFun x i))) := by
  obtain ⟨a, c, ha, hc⟩ := clear_basis f b
  refine ⟨a * c, ?_⟩
  intro h hh w
  obtain ⟨z, rfl⟩ := hh
  constructor
  · rintro i x ⟨r, hr⟩
    rw [← mul_smul, hr, IsScalarTower.algebraMap_smul]
    change (a.val * c.val * z * r) • b i ∈ _
    rw [show a.val * c.val * z * r = (c.val * z * r) * a.val by ring, mul_smul]
    exact (LinearMap.range f).smul_mem _ (ha i)
  · rintro x ⟨y, hy⟩ i
    have h := hc y i
    rw [hy, map_smul, Pi.smul_apply, smul_eq_mul] at h
    change IsLocalization.IsInteger R ((a.val * c.val * z) • (w * b.equivFun x i))
    rw [show a.val * c.val * z = (a.val * z) * c.val by ring, mul_smul]
    exact IsLocalization.isInteger_smul h

end Q473Plus.Volume
