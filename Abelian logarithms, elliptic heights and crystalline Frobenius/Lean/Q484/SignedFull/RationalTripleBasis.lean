import Q484.SignedFull.RationalTriple
namespace Q484.Signed
open Module Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Type) [Field M] [CharZero M] {U : Submodule ℚ (ι → ℚ)}

theorem rationalExtend_basis (b : Basis κ ℚ U) :
    ∃ d : Basis κ M (rationalExtend M U), cmColumns d = (cmColumns b).map (algebraMap ℚ M) := by
  let v : κ → rationalExtend M U := fun j =>
    ⟨_,(rationalExtend_mem M U (b j).val).mpr (b j).property⟩
  have hv : LinearIndependent M v := by
    obtain ⟨l, hl⟩ := (Algebra.linearMap ℚ M).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (algebraMap ℚ M).injective)
    have hl₁ : l 1 = 1 := by simpa using LinearMap.congr_fun hl (1 : ℚ)
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    by_contra hj
    have he : ∑ i, l ((c j)⁻¹ * c i) • b i = 0 := by
      apply (show Function.Injective U.subtype from Subtype.val_injective)
      funext t
      have hz := congrFun (congrArg (rationalExtend M U).subtype hc) t
      simp only [map_sum, map_smul, Submodule.subtype_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, map_zero, Pi.zero_apply, v] at hz ⊢
      have h := congrArg (fun x => l ((c j)⁻¹ * x)) hz
      simp only [Finset.mul_sum, map_sum, mul_zero, map_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_comm ((c j)⁻¹ * c i), ← Algebra.smul_def, map_smul,
        smul_eq_mul, mul_comm]
    have h := Fintype.linearIndependent_iff.mp b.linearIndependent _ he j
    simp [hj,hl₁] at h
  have hs : ⊤ ≤ Submodule.span M (Set.range v) := by
    intro y _
    let P := Submodule.span M (Set.range v)
    have le : rationalExtend M U ≤ P.map (rationalExtend M U).subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      refine ⟨∑ j, algebraMap ℚ M (b.repr x j) • v j,
        P.sum_mem fun j _ => P.smul_mem _ (Submodule.subset_span (Set.mem_range_self j)),?_⟩
      funext i
      have e := congrFun (congrArg U.subtype (b.sum_repr x)) i
      simp only [map_sum, map_smul, Submodule.subtype_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, v] at e ⊢
      rw [← e,map_sum]
      simp only [map_mul]
    obtain ⟨w,hw,ew⟩ := le y.property
    exact (show w = y from Subtype.ext ew) ▸ hw
  refine ⟨Basis.mk hv hs, ?_⟩
  ext i j
  simp [cmColumns, Basis.mk_apply, v]

end Q484.Signed
