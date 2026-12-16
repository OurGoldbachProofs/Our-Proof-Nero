import Q473Plus.Exact.ColumnBasisIntegral
namespace Q473Plus.Exact
open Matrix Module
variable {p m : ℕ} [Fact p.Prime] {S I J : Type} [Fintype I]
local notation "N" => Fin m
theorem weighted_full (L : Submodule ℤ_[p] (N → ℤ_[p]))
    (hr : finrank ℤ_[p] L = finrank ℤ_[p] (N → ℤ_[p]))
    (v : S → J → I → N → ℚ_[p]) (s : S) (d : I → ℤ)
    (gen : L.map integralInclusion = Submodule.span ℤ_[p] (Set.range fun j =>
      ∑ i, (p : ℚ_[p]) ^ d i • v s j i)) :
    Submodule.span ℚ_[p] (Set.range fun t : S × J × I => v t.1 t.2.1 t.2.2) = ⊤ := by
  let M := Submodule.span ℚ_[p] (Set.range fun t : S × J × I => v t.1 t.2.1 t.2.2)
  have sub : L.map integralInclusion ≤ M.restrictScalars ℤ_[p] := by
    rw [gen]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact M.sum_mem fun i _ => M.smul_mem _ (Submodule.subset_span ⟨(s,j,i),rfl⟩)
  obtain ⟨B,V,bv,eq⟩ := columnBasis_integral L hr
  rw [eq] at sub
  apply top_unique
  intro x _
  have h : ∑ j, (V *ᵥ x) j • (fun i => B i j) = x := by
    refine Eq.trans ?_ (show B *ᵥ (V *ᵥ x) = x by rw [mulVec_mulVec,bv,one_mulVec])
    funext i
    simp [Finset.sum_apply,mulVec,dotProduct,mul_comm]
  rw [← h]
  exact M.sum_mem fun j _ => M.smul_mem _ (sub (Submodule.subset_span ⟨j,rfl⟩))
end Q473Plus.Exact
