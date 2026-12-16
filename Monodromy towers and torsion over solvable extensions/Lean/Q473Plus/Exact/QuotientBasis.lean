import Q473Plus.Exact.QuotientTower

noncomputable section
namespace Q473Plus.Exact
open Module

variable {p : ℕ} [Fact p.Prime] {N : Type*} [Fintype N] [DecidableEq N]

theorem integralSmithBasis (S : Submodule ℤ_[p] (N → ℤ_[p]))
    (hr : finrank ℤ_[p] S = finrank ℤ_[p] (N → ℤ_[p])) :
    ∃ (b : Basis N ℤ_[p] (N → ℤ_[p])) (e : N → ℕ),
      S = Submodule.span ℤ_[p] (Set.range fun i => (p : ℤ_[p]) ^ e i • b i) := by
  obtain ⟨b,a,c,h⟩ := Submodule.exists_smith_normal_form_of_rank_eq (Pi.basisFun ℤ_[p] N) hr
  have ha (i : N) : a i ≠ 0 := by
    intro hz
    apply c.ne_zero i
    apply Subtype.ext
    rw [h i,hz,zero_smul]
    rfl
  let u (i : N) := PadicInt.unitCoeff (ha i)
  have hc (i : N) : (c i : N → ℤ_[p]) =
      (u i : ℤ_[p]) • ((p : ℤ_[p]) ^ (a i).valuation • b i) := by
    rw [h i, ← mul_smul]
    exact congrArg (fun r : ℤ_[p] => r • b i) (PadicInt.unitCoeff_spec (ha i))
  refine ⟨b,fun i => (a i).valuation,le_antisymm ?_ ?_⟩
  · intro x hx
    have he := congrArg S.subtype (c.sum_repr ⟨x,hx⟩)
    rw [map_sum] at he
    change (∑ i, S.subtype (c.repr ⟨x,hx⟩ i • c i)) = x at he
    rw [← he]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul, Submodule.subtype_apply, hc i]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    have hm := S.smul_mem (↑(u i)⁻¹ : ℤ_[p]) (c i).property
    rw [hc i, ← mul_smul, Units.inv_mul, one_smul] at hm
    exact hm

end Q473Plus.Exact
