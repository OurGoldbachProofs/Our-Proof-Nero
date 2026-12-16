import Q484.Rank.ZeroChart
import Q484.Rank.ProjectedLog

namespace Q484.Rank
open Module Q484.Geometry
open scoped CategoryTheory.MonObj

/-- In rank zero every projected logarithm vanishes, for any matrix. -/
theorem projected_zero (p : ℕ) [Fact p.Prime] (A : AbelianVariety ℚ)
    {ρ : Type} [Fintype ρ] [Subsingleton (TensorProduct ℤ ℚ A.points)]
    (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p])) (Γ : AddSubgroup A.points)
    (n : ℕ) (q : Matrix (Fin n) ρ ℚ) :
    finrank ℚ_[p] (Submodule.span ℚ_[p] (Set.range fun x : Γ =>
      rationalProjection ℚ_[p] q (log (A.extend ℚ_[p] x.val)))) =
      min n (finrank ℤ Γ) := by
  have hinj := rationalLift_injective Γ.subtype (fun _ _ h => Subtype.ext h)
  have hr : 0 = finrank ℤ Γ := by
    refine integral_finrank_eq Γ (rationalTensor A.points) (fun i : Fin 0 => Fin.elim0 i) ?_ ?_
    · exact Fintype.linearIndependent_iff.mpr (fun _ _ i => Fin.elim0 i)
    intro x
    have hx : rationalTensor Γ x = 0 := hinj (Subsingleton.elim _ _)
    obtain ⟨a, ha, hz⟩ := (rationalTensor_eq_zero_iff x).mp hx
    exact ⟨a, ha, hz.symm ▸ Submodule.zero_mem _⟩
  have hz : Submodule.span ℚ_[p] (Set.range fun x : Γ =>
      rationalProjection ℚ_[p] q (log (A.extend ℚ_[p] x.val))) = ⊥ := by
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    change rationalProjection ℚ_[p] q ((log.comp (A.extend ℚ_[p])) x.val) = 0
    rw [← rationalLift_apply, Subsingleton.elim (rationalTensor A.points x.val) 0,
      map_zero, map_zero]
  simp [hz, ← hr]

end Q484.Rank
