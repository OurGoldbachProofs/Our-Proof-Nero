import Q484.HeightFull.ChartWords
import Q484.HeightGrid.CorrectedSite

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial
noncomputable section
variable {I J F V : Type} [Field F] [CharZero F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)
    (u : V → MarkParam I J) (D : MvPolynomial V F)
    (T : Word I J r → MvPolynomial (MarkParam I J) F)
    (φ : MvPolynomial (MarkParam I J) F →+* ℂ)

theorem chartWords_arch_eq (y : Word I J r → ℂ) :
    (∑ w, φ (chartWords r u D T w) * y w) =
    (∑ w, φ (T w) * y w) +
      (φ (rename u D) - ∑ w, φ (T w) * pureCoordinates (2*r) (direction I J ℂ) w) *
       y (fun _ => .scalar) := by
  have hc (w : Word I J r) :
      φ (C (pureCoordinates (2*r) (direction I J F) w)) =
        pureCoordinates (2*r) (direction I J ℂ) w := by
    change (φ.comp C) _ = _
    unfold pureCoordinates
    rw [map_prod]
    refine Finset.prod_congr rfl ?_
    intro i _
    rw [← direction_cast (K := F), ← direction_cast (K := ℂ), map_ratCast]
  simp only [chartWords, map_add, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem (fun _ => .scalar) (Finset.mem_univ _) ]
  · simp only [if_true, map_sub, map_sum, map_mul, hc]
  · intro w _ hw
    simp [hw]

theorem chartWords_arch_residual (M : Word I J r → ℂ) {δ ε : ℝ}
    (hd : ‖φ (rename u D) - ∑ w, M w * pureCoordinates (2*r) (direction I J ℂ) w‖ ≤ δ)
    (ht : ∑ w, ‖M w - φ (T w)‖ ≤ ε) :
    ‖φ (rename u D) - ∑ w, φ (T w) * pureCoordinates (2*r) (direction I J ℂ) w‖ ≤ δ + ε := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ w, M w *
    pureCoordinates (2*r) (direction I J ℂ) w) _).trans (add_le_add hd ?_)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans ht)
  intro w _
  rw [← sub_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (direction_norm r w)

theorem chartWords_arch_mass :
    ∑ w, ‖φ (chartWords r u D T w)‖ ≤
      ‖φ (rename u D)‖ + 2 * ∑ w, ‖φ (T w)‖ := by
  have hr := chartWords_arch_residual r u D T φ (fun _ => 0)
    (δ := ‖φ (rename u D)‖) (ε := ∑ w, ‖φ (T w)‖) (by simp) (by simp)
  have h := chartWords_arch_eq r u D T φ (fun w => if w = (fun _ => .scalar) then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  calc
    _ ≤ ∑ w, (‖φ (T w)‖ + if w = (fun _ => .scalar) then
        ‖φ (rename u D)‖ + ∑ l, ‖φ (T l)‖ else 0) := by
      refine Finset.sum_le_sum fun w _ => ?_
      split
      · next hw => rw [hw,h]; exact (norm_add_le _ _).trans (add_le_add le_rfl hr)
      · next hw => simp [chartWords,hw]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]; ring

end
end Q484.HeightGrid
