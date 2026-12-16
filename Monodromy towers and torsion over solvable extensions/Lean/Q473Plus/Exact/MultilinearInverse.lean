import Q473Plus.Exact.OrderedScalar
namespace Q473Plus.Exact
open Finset FormalMultilinearSeries NormedSpace
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]

theorem ordered_inverse (n : ℕ) (v : Fin n → A) :
    ((ofScalars A (scalarLog p)).comp (expSeries ℚ_[p] A)) n v =
      (if n = 1 then (1 : ℚ_[p]) else 0) • (List.ofFn v).prod := by
  change ((ofScalars A (scalarLog p)).comp (ofScalars A (scalarExp p))) n v = _
  rw [FormalMultilinearSeries.comp,ContinuousMultilinearMap.sum_apply]
  simp only [ordered_scalar]
  rw [← Finset.sum_smul,← scalar_inverse]
  congr 1
  have maps : ∀ u ∈ (univ : Finset (Composition n)), u.length ∈ range (n+1) :=
    fun u _ => mem_range.mpr (Nat.lt_succ_of_le u.length_le)
  rw [← sum_fiberwise_of_maps_to maps]
  apply Finset.sum_congr rfl
  intro k _
  rw [← pieces_power,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [(mem_filter.mp hu).2,smul_eq_mul]

theorem multilinear_inverse :
    (ofScalars A (scalarLog p)).comp (expSeries ℚ_[p] A) =
      FormalMultilinearSeries.id ℚ_[p] A 0 := by
  ext n v
  rw [ordered_inverse]
  rcases n with _|_|n
  · simp [id_apply_zero]
  · simp [id_apply_one,List.ofFn_succ]
  · rw [id_apply_of_one_lt _ _ _ (by omega),_root_.zero_apply]
    simp

theorem reverse_series (Q : FormalMultilinearSeries ℚ_[p] ℚ_[p] A)
    (zero : Q.coeff 0 = 0) :
    (ofScalars A (scalarLog p)).comp ((expSeries ℚ_[p] A).comp Q) = Q := by
  rw [← FormalMultilinearSeries.comp_assoc,multilinear_inverse]
  change Q 0 1 = 0 at zero
  rw [← zero]
  exact FormalMultilinearSeries.id_comp Q 1
end Q473Plus.Exact
