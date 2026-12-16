import Q484.Curve.KernelEmbedding
import Q484.Curve.CMRank
import Q484.Rank.Rationalization
import Q484.Rank.TensorLog

namespace Q484.Curve
open Module Rank

theorem kernelTensorRank {A : Type*} [AddCommGroup A] (Γ : AddSubgroup A)
    (h : finrank ℤ Γ = 2) :
    finrank ℚ (Submodule.span ℚ (rationalTensor A '' (Γ : Set A))) = 2 := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank h.ge
  have hi := hv.of_isLocalizedModule ℚ (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ Γ 1)
  let j := rationalLift ((rationalTensor A).comp Γ.subtype)
  have hj : Function.Injective j := rationalLift_injective Γ.subtype
    (fun _ _ he => Subtype.ext he)
  have hq : LinearIndependent ℚ (fun i => rationalTensor A (v i : A)) := by
    have hp := hi.map' j (LinearMap.ker_eq_bot.mpr hj)
    change LinearIndependent ℚ (fun i => j (rationalTensor Γ (v i))) at hp
    simpa only [j,rationalLift_apply,AddMonoidHom.comp_apply,AddSubgroup.coe_subtype] using hp
  apply rationalization_finrank_eq Γ (rationalTensor A) v hq
  intro x
  by_contra! hn
  have ext : LinearIndependent ℤ (Fin.cons x v) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    rw [Fin.sum_univ_succ] at hc
    simp only [Fin.cons_zero, Fin.cons_succ] at hc
    have hz : c 0 = 0 := by
      by_contra hne
      apply hn (c 0) hne
      rw [eq_neg_of_add_eq_zero_left hc]
      apply Submodule.neg_mem
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self k))
    rw [hz, zero_smul, zero_add] at hc
    exact Fin.cases hz (fun k => Fintype.linearIndependent_iff.mp hv
      (fun j => c j.succ) hc k) i
  have hf : Module.rank ℤ Γ < Cardinal.aleph0 := by
    by_contra! hn'
    unfold Module.finrank at h
    rw [Cardinal.toNat_apply_of_aleph0_le hn'] at h
    contradiction
  have hle := Cardinal.toNat_le_toNat (Submodule.rank_le
    (Submodule.span ℤ (Set.range (Fin.cons x v)))) hf
  change finrank ℤ (Submodule.span ℤ (Set.range (Fin.cons x v))) ≤ finrank ℤ Γ at hle
  rw [finrank_span_eq_card ext,h] at hle
  norm_num at hle

end Q484.Curve
