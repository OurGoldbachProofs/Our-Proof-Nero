import LebBase
open Real MeasureTheory
open scoped Real BigOperators
noncomputable section
namespace Leb
variable {n : ℕ} {L H : ℝ → ℝ → ℝ}

private theorem densCont (x : Fin n → ℝ) : Continuous (density x) := by
  unfold density p nodal
  fun_prop

private theorem sliceCont (hL : Continuous (Function.uncurry L)) (s : ℝ) :
    Continuous (fun t => L t s) :=
  hL.comp (continuous_id.prodMk (continuous_const (y := s)))

theorem paired_mono (x : Fin n → ℝ) (hL : Continuous (Function.uncurry L))
    (hH : Continuous (Function.uncurry H)) (le : ∀ t s, L t s ≤ H t s) :
    paired x L ≤ paired x H := by
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (by unfold atom w; positivity)
  refine intervalIntegral.integral_mono (by linarith [Real.pi_pos])
    (((densCont x).mul (sliceCont hL (phi x j))).intervalIntegrable _ _)
    (((densCont x).mul (sliceCont hH (phi x j))).intervalIntegrable _ _) ?_
  intro t
  exact mul_le_mul_of_nonneg_left (le t _) (abs_nonneg _)

theorem angle_swap (hL : Continuous (Function.uncurry L)) :
    (∫ t in (-π)..π, ∫ s in (-π)..π, L t s) =
    ∫ s in (-π)..π, ∫ t in (-π)..π, L t s := by
  simp only [intervalIntegral.integral_of_le (show -π ≤ π by linarith [Real.pi_pos])]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  apply IntegrableOn.mono_set
    (hL.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := -π) (b := π)).prod (isCompact_Icc (a := -π) (b := π))))
  exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self

private theorem poissonCont (hn : 2 ≤ n) : Continuous (poisson (r n)) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hh : 0 < h n := by
    have := Real.log_pos hn'
    unfold h
    positivity
  have hr : r n < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)
  have hp : 0 < r n := Real.exp_pos _
  unfold poisson
  refine continuous_const.div (show Continuous (fun t => 1-2*r n*Real.cos t+r n^2) by fun_prop) ?_
  intro t
  change 1 - 2*r n*Real.cos t + r n^2 ≠ 0
  have := mul_le_mul_of_nonneg_left (Real.cos_le_one t) hp.le
  exact ne_of_gt (by nlinarith [sq_pos_of_pos (sub_pos.mpr hr)])

set_option maxHeartbeats 700000 in
private theorem transport_first (hn : 2 ≤ n) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ t in (-π)..π, f t * smooth (r n) g t) =
    ∫ s in (-π)..π, smooth (r n) f s * g s := by
  have hp := poissonCont hn
  have swap := angle_swap (L := fun t s => f t * (poisson (r n) (t-s) * g s))
    (by unfold Function.uncurry; fun_prop)
  unfold smooth
  have outer : (∫ t in (-π)..π, f t * ((1 / (2*π)) * ∫ s in (-π)..π, poisson (r n) (t-s) * g s)) =
      (1 / (2*π)) * ∫ t in (-π)..π, ∫ s in (-π)..π, f t * (poisson (r n) (t-s) * g s) := by
    simp only [intervalIntegral.integral_const_mul]
    simp_rw [mul_left_comm (f _) (1 / (2*π))]
    rw [intervalIntegral.integral_const_mul]
  rw [outer, swap, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [mul_assoc, ← intervalIntegral.integral_mul_const]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  unfold poisson
  rw [← Real.cos_neg (s-t), neg_sub]
  ring

private theorem transport_second (x : Fin n → ℝ) (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (∑ j, atom x j * smooth (r n) f (phi x j)) =
    ∫ s in (-π)..π, f s * smoothB x s := by
  have hp := poissonCont hn
  have hsum := intervalIntegral.integral_finsetSum
    (μ := volume) (a := -π) (b := π) (s := Finset.univ)
    (f := fun j s => f s * (1 / (2*π) * (poisson (r n) (s - phi x j) * atom x j)))
    (fun j _ => (show Continuous _ from by fun_prop).intervalIntegrable _ _)
  unfold smoothB
  simp_rw [Finset.mul_sum]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro j _
  unfold smooth
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  unfold poisson
  dsimp only
  rw [← Real.cos_neg (s-phi x j), neg_sub]
  ring

theorem transport (x : Fin n → ℝ) (hn : 2 ≤ n)
    (hL : Continuous (Function.uncurry L))
    (inv : ∀ t s, smooth (r n) (fun u => smooth (r n) (L u) s) t = H t s) :
    paired x H = ∫ t in (-π)..π, ∫ s in (-π)..π, L t s * smoothA x t * smoothB x s := by
  have hp := poissonCont hn
  have hc : ∀ s, Continuous fun u => smooth (r n) (L u) s := by
    intro s
    unfold smooth
    apply continuous_const.mul
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (hp.comp (continuous_const.sub continuous_snd)).mul hL
  have ha : Continuous (smoothA x) := by
    unfold smoothA smooth
    apply continuous_const.mul
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (hp.comp (continuous_fst.sub continuous_snd)).mul ((densCont x).comp continuous_snd)
  have hh := intervalIntegral.integral_finsetSum
    (μ := volume) (a := -π) (b := π) (s := Finset.univ)
    (f := fun j t => atom x j * (smoothA x t * smooth (r n) (L t) (phi x j)))
    (fun j _ => (continuous_const.mul (ha.mul (hc _))).intervalIntegrable _ _)
  unfold paired
  simp_rw [← inv,transport_first hn (densCont x) (hc _)]
  change (∑ j, atom x j * ∫ t in (-π)..π, smoothA x t * smooth (r n) (L t) (phi x j)) = _
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← hh]
  apply intervalIntegral.integral_congr
  intro t _
  have ht : Continuous (L t) := hL.comp ((continuous_const (y := t)).prodMk continuous_id)
  simp_rw [mul_left_comm (atom x _) (smoothA x t), ← Finset.mul_sum, transport_second x hn ht,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  ring
#print axioms transport
#print axioms paired_mono
end Leb
