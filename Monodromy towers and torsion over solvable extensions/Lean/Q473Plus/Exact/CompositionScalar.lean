import Q473Plus.Exact.CompositionPower
namespace Q473Plus.Exact
open Finset FormalMultilinearSeries
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]

theorem scalar_comp (c : ℕ → ℚ_[p]) (Q : FormalMultilinearSeries ℚ_[p] ℚ_[p] A) (n : ℕ) :
    ((ofScalars A c).comp Q).coeff n =
      ∑ k ∈ range (n+1), c k • logPower Q.coeff k n := by
  have h (u : Composition n) : (ofScalars A c).compAlongComposition Q u 1 =
      c u.length • (u.blocks.map Q.coeff).prod := by
    rw [compAlongComposition_apply,ofScalars,ContinuousMultilinearMap.smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply]
    have e : Q.applyComposition u 1 = Q.coeff ∘ u.blocksFun := rfl
    rw [e,← List.map_ofFn,u.ofFn_blocksFun]
  change ((ofScalars A c).comp Q) n 1 = _
  rw [FormalMultilinearSeries.comp,ContinuousMultilinearMap.sum_apply]
  simp only [h]
  have maps : ∀ u ∈ (univ : Finset (Composition n)), u.length ∈ range (n+1) :=
    fun u _ => mem_range.mpr (Nat.lt_succ_of_le u.length_le)
  rw [← sum_fiberwise_of_maps_to maps]
  apply Finset.sum_congr rfl
  intro k _
  rw [← pieces_power,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [(mem_filter.mp hu).2]
end Q473Plus.Exact
