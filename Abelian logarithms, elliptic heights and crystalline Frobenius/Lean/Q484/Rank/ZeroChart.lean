import Q484.Rank.TensorLog
import Q484.Rank.IntegralRank
import Q484.Geometry.Abelian

namespace Q484.Rank
open Module Q484.Geometry
open scoped Classical CategoryTheory.MonObj

theorem zero_chart (p : ℕ) [Fact p.Prime] (A : AbelianVariety ℚ)
    {ρ : Type} [Fintype ρ] [Subsingleton (TensorProduct ℤ ℚ A.points)]
    [TopologicalSpace (A.pointsOver ℚ_[p])]
    (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p])) (hlog : Continuous log)
    (Γ : AddSubgroup A.points) (U : AddSubgroup (A.pointsOver ℚ_[p])) :
    ∃ S : Submodule ℚ_[p] (ρ → ℚ_[p]),
      finrank ℚ_[p] S = min (Fintype.card ρ) (finrank ℤ Γ) ∧
      log '' (closure ((Γ.map (A.extend ℚ_[p]) : AddSubgroup (A.pointsOver ℚ_[p])) : Set (A.pointsOver ℚ_[p])) ∩ (U : Set (A.pointsOver ℚ_[p]))) ⊆ (S : Set (ρ → ℚ_[p])) ∧
      IsOpen {y : S | (y : ρ → ℚ_[p]) ∈ log '' (closure ((Γ.map (A.extend ℚ_[p]) : AddSubgroup (A.pointsOver ℚ_[p])) : Set (A.pointsOver ℚ_[p])) ∩ (U : Set (A.pointsOver ℚ_[p])))} := by
  have hinj := rationalLift_injective Γ.subtype (fun _ _ h => Subtype.ext h)
  have hr : 0 = finrank ℤ Γ := by
    refine integral_finrank_eq Γ (rationalTensor A.points) (fun i : Fin 0 => Fin.elim0 i) ?_ ?_
    · exact Fintype.linearIndependent_iff.mpr (fun _ _ i => Fin.elim0 i)
    intro x
    have hx : rationalTensor Γ x = 0 := hinj (Subsingleton.elim _ _)
    obtain ⟨a, ha, hz⟩ := (rationalTensor_eq_zero_iff x).mp hx
    exact ⟨a, ha, hz.symm ▸ Submodule.zero_mem _⟩
  have hz : closure (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) ⊆
      {x | log x = 0} := by
    apply closure_minimal _ (isClosed_eq hlog continuous_const)
    rintro _ ⟨x, _, rfl⟩
    change (log.comp (A.extend ℚ_[p])) x = 0
    rw [← rationalLift_apply, Subsingleton.elim (rationalTensor A.points x) 0, map_zero]
  refine ⟨⊥, by simp [← hr], ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hz hx.1
  · have he : ∀ y : (⊥ : Submodule ℚ_[p] (ρ → ℚ_[p])), y.val = 0 :=
      fun y => y.property
    apply isOpen_iff_mem_nhds.mpr
    intro y _
    apply Filter.mem_of_superset Filter.univ_mem
    intro z _
    exact ⟨0, ⟨subset_closure (AddSubgroup.zero_mem _), U.zero_mem⟩,
      (map_zero log).trans (he z).symm⟩

end Q484.Rank
