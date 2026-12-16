import Mathlib

namespace Q484.Crystal
open Filter
open scoped PeriodPair Topology

noncomputable def traceNegativeZetaTerm (w z : ℂ) : ℂ :=
  -(z-w)⁻¹ - w⁻¹ - z/w^2

theorem trace_negative_zeta_bound (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖ < r)
    (w : ℂ) (hw : 2*r ≤ ‖w‖) :
    ‖traceNegativeZetaTerm w z‖ ≤ 2*r^2*‖w‖^(-3 : ℝ) := by
  have hw' : 0 < ‖w‖ := by linarith
  have hn : w ≠ 0 := norm_pos_iff.mp hw'
  have h : z-w ≠ 0 := sub_ne_zero.mpr (by rintro rfl; linarith)
  have e : traceNegativeZetaTerm w z = -(z^2/((z-w)*w^2)) := by
    unfold traceNegativeZetaTerm
    field_simp
    ring
  rw [e,norm_neg,norm_div,norm_mul,norm_pow,norm_pow]
  calc
    _ ≤ r^2 / ((‖w‖/2)*‖w‖^2) := by
      have hlow : ‖w‖ / 2 ≤ ‖z-w‖ := by
        rw [norm_sub_rev]
        exact le_trans (by linarith) (norm_sub_norm_le w z)
      gcongr
    _ = 2*r^2/‖w‖^3 := by field
    _ = _ := by norm_cast

theorem trace_negative_zeta_deriv (w z : ℂ) (h : z ≠ w) :
    HasDerivAt (traceNegativeZetaTerm w) (1/(z-w)^2 - 1/w^2) z := by
  have hd := (((((hasDerivAt_id' z).sub_const w).inv (sub_ne_zero.mpr h)).neg).sub_const
    w⁻¹).sub ((hasDerivAt_id' z).div_const (w^2))
  rw [neg_div,neg_neg] at hd
  exact hd

variable (L : PeriodPair)

theorem trace_negative_zeta_sum :
    HasSumLocallyUniformly (fun w : L.lattice => traceNegativeZetaTerm w.val)
      (fun z => ∑' w : L.lattice, traceNegativeZetaTerm w.val z) := by
  refine L.hasSumLocallyUniformly_aux (u := fun r w => 2*r^2*‖w‖^(-3 : ℝ)) _
    (fun _ _ => (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr =>
    Filter.eventually_atTop.mpr ⟨2*r,?_⟩
  rintro _ h z hz l rfl
  exact trace_negative_zeta_bound r hr z hz l.val h

noncomputable def tracePeriodZeta (z : ℂ) : ℂ :=
  -(∑' w : L.lattice, traceNegativeZetaTerm w.val z)

theorem trace_period_zeta_deriv (z : ℂ) (hz : z ∉ L.lattice) :
    HasDerivAt (tracePeriodZeta L) (-℘[L] z) z := by
  have hd : HasDerivAt (fun u => ∑' w : L.lattice, traceNegativeZetaTerm w.val u)
      (℘[L] z) z := by
    refine hasDerivAt_of_tendstoLocallyUniformlyOn
      (f := fun s : Finset L.lattice => fun u => ∑ w ∈ s, traceNegativeZetaTerm w.val u)
      L.isClosed_lattice.isOpen_compl L.hasSumLocallyUniformly_weierstrassP.tendstoLocallyUniformlyOn
      ?_ (fun u _ => (trace_negative_zeta_sum L).hasSum) hz
    filter_upwards with s u hu
    exact HasDerivAt.fun_sum fun w _ => trace_negative_zeta_deriv w.val u
      (fun h => hu (h.symm ▸ w.property))
  exact hd.neg

theorem trace_period_zeta_neg (z : ℂ) : tracePeriodZeta L (-z) = -tracePeriodZeta L z := by
  unfold tracePeriodZeta
  apply congrArg Neg.neg
  rw [← (Equiv.neg L.lattice).tsum_eq,← tsum_neg]
  refine tsum_congr fun w => ?_
  change traceNegativeZetaTerm (-w.val) (-z) = -traceNegativeZetaTerm w.val z
  rw [traceNegativeZetaTerm,traceNegativeZetaTerm,show -z - -w.val = -(z-w.val) by ring,
    inv_neg,inv_neg,neg_sq,neg_div]
  ring

end Q484.Crystal
