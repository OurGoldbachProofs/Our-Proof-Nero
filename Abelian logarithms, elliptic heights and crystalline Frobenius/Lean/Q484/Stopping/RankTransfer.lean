import Q484.Stopping.ComplexRank
import Q484.Stopping.RationalIndex

namespace Q484.Stopping
open Q484.Main Module

theorem equation_rank_transfer {κ : Type} [Fintype κ] (F : Set (κ → ℤ)) :
    finrank ℂ (equationSpace ℂ F) = finrank ℚ (equationSpace ℚ F) := by
  classical
  apply le_antisymm
  · rw [rational_equation_rank]
    exact complex_rank_le_integral F
  let b := Module.finBasis ℚ (equationSpace ℚ F)
  let a : Fin (finrank ℚ (equationSpace ℚ F)) → equationSpace ℂ F := fun j =>
    ⟨fun i => ((b j).val i : ℂ), by
      rw [equationSpace_complexify]
      exact Submodule.subset_span ⟨(b j).val, (b j).property, rfl⟩⟩
  have li : LinearIndependent ℂ a := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    let d := Module.Free.chooseBasis ℚ ℂ
    apply d.repr.injective
    rw [map_zero]
    apply Finsupp.ext
    intro t
    change d.coord t (c j) = 0
    refine Fintype.linearIndependent_iff.mp b.linearIndependent (fun k => d.coord t (c k)) ?_ j
    apply Subtype.ext
    funext i
    have hi := congrArg (fun x : equationSpace ℂ F => x.val i) hc
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, a] at hi ⊢
    have he : ∑ k, (b k).val i • c k = 0 := by
      simpa only [Rat.smul_def, mul_comm] using hi
    have ht := congrArg (d.coord t) he
    rw [map_sum, map_zero] at ht
    simpa only [map_smul, smul_eq_mul, mul_comm] using ht
  simpa using li.fintype_card_le_finrank

end Q484.Stopping
