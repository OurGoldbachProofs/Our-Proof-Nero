import Q484.Tubes.ProjectiveNorm
import Mathlib

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.FourierCut
open Q484.Main Q484.Tubes Q484.Geometry Q484.Projection.ProjectiveChart

attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {n : ℕ} {K : Type} [Field K]
    {y : Spec (.of ℂ) ⟶ space (Fin n) K} {x : Fin n → ℂ}

theorem normalized_projectiveNorm (hx : Normalized y x) (i : Fin n) :
    projectiveNorm y i = ‖x i‖ / Real.sqrt (∑ k, ‖x k‖ ^ 2) := by
  obtain ⟨j, hj⟩ := hx.unit
  have hm := (hx.mem j).mp (by rw [hj]; exact one_ne_zero)
  have he : affineCoord y j hm = x := by
    funext k
    simpa only [hj, one_mul] using (hx.chart j hm k).symm
  rw [projectiveNorm_eq y i j hm, he]

theorem projectiveNorm_le_normalized (hx : Normalized y x) (i : Fin n) :
    projectiveNorm y i ≤ ‖x i‖ := by
  obtain ⟨j, hj⟩ := hx.unit
  have hl : 1 ≤ Real.sqrt (∑ k, ‖x k‖ ^ 2) := by
    apply (Real.le_sqrt zero_le_one (Finset.sum_nonneg fun k _ => sq_nonneg _)).mpr
    have ht := Finset.single_le_sum (f := fun k => ‖x k‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    simpa only [hj, norm_one] using ht
  rw [normalized_projectiveNorm hx]
  exact div_le_self (norm_nonneg _) hl

theorem normalized_pivot (hx : Normalized y x) :
    ∃ j, x j = 1 ∧ inChart y j ∧ 1 / Real.sqrt (n : ℝ) ≤ projectiveNorm y j := by
  obtain ⟨j, hj⟩ := hx.unit
  have hm := (hx.mem j).mp (by rw [hj]; exact one_ne_zero)
  refine ⟨j, hj, hm, ?_⟩
  have hp := (projectiveNorm_pos y j).mpr hm
  rw [normalized_projectiveNorm hx, hj, norm_one] at hp ⊢
  have hl : (∑ k, ‖x k‖ ^ 2) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _k : Fin n, (1 : ℝ) ^ 2 :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hx.bound k) _
      _ = _ := by simp
  exact one_div_le_one_div_of_le (one_div_pos.mp hp) (Real.sqrt_le_sqrt hl)

theorem normalized_denominator (hx : Normalized y x) (j : Fin n) {δ : ℝ}
    (hδ : 0 < δ) (hl : δ ≤ projectiveNorm y j) :
    δ ≤ ‖x j‖ ∧ ∃ hj : inChart y j, ∀ i,
      affineCoord y j hj i = x i / x j ∧ ‖affineCoord y j hj i‖ ≤ δ⁻¹ := by
  have hb := hl.trans (projectiveNorm_le_normalized hx j)
  have hj := (projectiveNorm_pos y j).mp (hδ.trans_le hl)
  refine ⟨hb, hj, fun i => ?_⟩
  have he : affineCoord y j hj i = x i / x j :=
    (eq_div_iff ((hx.mem j).mpr hj)).mpr ((mul_comm _ _).trans (hx.chart j hj i).symm)
  refine ⟨he, ?_⟩
  rw [he, norm_div, ← one_div]
  exact (div_le_div_of_nonneg_right (hx.bound i) (norm_nonneg _)).trans
    (one_div_le_one_div_of_le hδ hb)

end Q484.FourierCut

