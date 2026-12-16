import Q484.AddSection.Changing
import Q484.AddSection.Iterate
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.AddSection
open Q484.Geometry Q484.Main Q484.AddBounds Q484.Projection.ProjectiveChart
noncomputable section
set_option maxHeartbeats 1600000

variable {K I L : Type} [Field K] [NormedField L] [Algebra K L] [Fintype I]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs0 : ∀ i (u : fieldSource K ⟶ standardObject A e i), u ≫ standardMap A e i = 1 → u ≫ s i = 1)

include hs0

theorem chart_torsion [IsUltrametricDist L] {C : ℝ} (hc : 0 ≤ C)
    (h : standardErrorBound E e s L C) (Y : E.ambientPoints L)
    (c : MaxChart e (E.project _ Y)) (n : ℕ) (hx : n • Y = 0) :
    ‖n • chartVector E e s Y c‖ ≤ C := by
  apply (pi_norm_le_iff_of_nonneg hc).mpr
  intro i
  rw [Pi.smul_apply]
  exact iterate_torsion (fun a => defaultVector E e s a i)
    (defaultVector_zero E e s hs0 i) hc Y _ (defaultVector_step E e s h Y c i) n hx

theorem chart_ultra [IsUltrametricDist L] [CharZero L] {C : ℝ} (hc : 0 ≤ C)
    (h : standardErrorBound E e s L C) (Y : E.ambientPoints L)
    (c : MaxChart e (E.project _ Y)) (R : E.ambientPoints L)
    (n j : ℕ) (hn : 0 < n) (hx : n • Y = j • R) :
    ‖chartVector E e s Y c‖ ≤ max C ‖defaultVector E e s R‖ / ‖(n : L)‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  refine (iterate_ultra (fun a => defaultVector E e s a i)
    (defaultVector_zero E e s hs0 i) hc (defaultVector_defect E e s h i) Y _
    (defaultVector_step E e s h Y c i) R n j hn hx).trans ?_
  exact div_le_div_of_nonneg_right (max_le_max le_rfl (norm_le_pi_norm _ i)) (norm_nonneg _)

theorem chart_arch [Algebra K ℂ] {C : ℝ} (hc : 0 ≤ C)
    (h : standardErrorBound E e s ℂ C) (Y : E.ambientPoints ℂ)
    (c : MaxChart e (E.project _ Y)) (R : E.ambientPoints ℂ)
    (n j : ℕ) (hn : 0 < n) (hx : n • Y = j • R) (hj : j ≤ n) :
    ‖chartVector E e s Y c‖ ≤ C + (C + ‖defaultVector E e s R‖) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  refine (iterate_arch (fun a => defaultVector E e s a i)
    (defaultVector_zero E e s hs0 i) hc (defaultVector_defect E e s h i) Y _
    (defaultVector_step E e s h Y c i) R n j hn hx hj).trans ?_
  exact add_le_add le_rfl (add_le_add le_rfl (norm_le_pi_norm _ i))
end
end Q484.AddSection
