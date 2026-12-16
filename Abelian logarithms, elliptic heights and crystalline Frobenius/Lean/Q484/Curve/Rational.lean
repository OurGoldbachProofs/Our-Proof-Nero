import Q484.Rank.Integration
import Q484.Rank.Rationalization
import Q484.Curve.Saturation

namespace Q484.Curve
open Module

/-- For points in the rational ambient group of §11 this gives the division
test on that group. The geometric ambient group requires §12's block argument. -/
theorem rational_test {D M ι ρ K P : Type*} [DivisionRing D] [Algebra ℚ D]
    [AddCommGroup M] [Module ℚ M] [Module D M] [IsScalarTower ℚ D M]
    [FiniteDimensional ℚ M] [Fintype ι] [Fintype ρ] [Field K] [CharZero K]
    [Module D (ρ → ℚ)] [IsScalarTower ℚ D (ρ → ℚ)] [AddCommGroup P]
    (b : Basis ι D M) (A : D → Matrix ρ ρ ℚ)
    (hA : ∀ (d : D) (v : ρ → ℚ) (r : ρ),
      (d • v) r = ∑ s, A d r s * v s)
    (L : M →ₗ[ℚ] (ρ → K))
    (hL : ∀ (d : D) (v : M) (r : ρ),
      L (d • v) r = ∑ s, algebraMap ℚ K (A d r s) * L v s)
    (hx : AlgebraicIndependent ℚ (fun z : ι × ρ => L (b z.1) z.2))
    (r : P →+ M) (hker : ∀ x, r x = 0 → ∃ t : ℕ, 0 < t ∧ t • x = 0)
    (Γ : AddSubgroup P)
    (low : finrank ℚ (Submodule.span ℚ (r '' (Γ : Set P))) < Fintype.card ρ) :
    logPreimage Γ (L.toAddMonoidHom.comp r) K = divisionSet Γ := by
  let U := Submodule.span ℚ (r '' (Γ : Set P))
  let W := Submodule.span K (L '' (U : Set M))
  have hr := Rank.rank_of_joint_independence b A hA L hL hx
  refine Set.Subset.antisymm ?_ (division_le_log Γ _)
  intro x hx'
  have hmem : L (r x) ∈ W := by
    unfold W U
    rw [Rank.log_span_rationalization_eq Γ r L]
    exact hx'
  let T := U ⊔ Submodule.span ℚ {r x}
  have ht : T ≤ (W.restrictScalars ℚ).comap L := by
    refine sup_le ?_ (Submodule.span_le.mpr ?_)
    · intro y hy
      change L y ∈ Submodule.span K (L '' (U : Set M))
      exact Submodule.subset_span ⟨y, hy, rfl⟩
    · intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact hmem
  have inc : Submodule.span K (L '' (T : Set M)) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    exact ht hy
  have le := Submodule.finrank_mono inc
  unfold W at le
  rw [hr T, hr U] at le
  change finrank ℚ U < Fintype.card ρ at low
  have eq := Submodule.eq_of_le_of_finrank_le (show U ≤ T from le_sup_left)
    (by omega)
  apply rational_span_division Γ r hker
  change r x ∈ U
  rw [eq]
  exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

end Q484.Curve
