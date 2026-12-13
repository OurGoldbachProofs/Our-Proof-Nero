import LebBase
open Real MeasureTheory Filter
open scoped Real Topology
noncomputable section
namespace Leb
theorem singular_combine (T : ℝ) (ht : 1 ≤ T)
    (coeff : HasSum (fun k : ℕ => 1 / ((2*((k:ℝ)+1))^2-1)) (1/2 : ℝ))
    (tail : ∀ v : ℝ, 1 ≤ v → |(∫ u in (0 : ℝ)..v, (1 - Real.cos u) / u) - Real.log v - Real.eulerMascheroniConstant| ≤ 3 / v)
    (series : HasSum (fun k : ℕ => (∫ u in (0 : ℝ)..2*((k:ℝ)+1)*T, (1-Real.cos u)/u) / ((2*((k:ℝ)+1))^2-1)) (π/4*(∫ u in 0..T, |Real.sin u|/u))) :
    Summable (fun k : ℕ => (Real.eulerMascheroniConstant + Real.log (2 * (k + 1 : ℝ))) / (4 * (k + 1 : ℝ)^2 - 1)) ∧ |(∫ u in 0..T, |Real.sin u|/u) - (2/π * Real.log T + π * constant / 4)| ≤ (6/π)/T := by
  have pt : 0 < T := by linarith
  let err (k : ℕ) := ((∫ u in (0 : ℝ)..2*((k:ℝ)+1)*T, (1-Real.cos u)/u) -
    Real.log (2*((k:ℝ)+1)*T) - Real.eulerMascheroniConstant) / ((2*((k:ℝ)+1))^2-1)
  have b := coeff.mul_left (3/T)
  have bound : ∀ k, ‖err k‖ ≤ 3/T * (1 / ((2*((k:ℝ)+1))^2-1)) := by
    intro k
    have hk : 1 ≤ 2*((k:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hd : 0 < (2*((k:ℝ)+1))^2-1 := by nlinarith
    have le : T ≤ 2*((k:ℝ)+1)*T := by nlinarith
    unfold err
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hd,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right ((tail _ (ht.trans le)).trans
      (div_le_div_of_nonneg_left (by norm_num) pt le)) hd.le
  have he := (Summable.of_norm_bounded b.summable bound)
  have hb := (norm_tsum_le_tsum_norm he.norm).trans
    (hasSum_le bound he.norm.hasSum b)
  have hc : HasSum (fun k : ℕ =>
      (Real.eulerMascheroniConstant + Real.log (2 * (k + 1 : ℝ))) / (4 * (k + 1 : ℝ)^2 - 1))
      (π/4*(∫ u in 0..T, |Real.sin u|/u) - ∑' k, err k - Real.log T * (1/2)) := by
    apply ((series.sub he.hasSum).sub (coeff.mul_left (Real.log T))).congr_fun
    intro k
    simp only [Pi.sub_apply,err,Real.log_mul (show 2*((k:ℝ)+1) ≠ 0 by positivity) pt.ne']
    rw [show (2*((k:ℝ)+1))^2 = 4*((k:ℝ)+1)^2 by ring]
    ring
  refine ⟨hc.summable,?_⟩
  rw [Real.norm_eq_abs] at hb
  rw [constant,hc.tsum_eq]
  convert (show |4/π * ∑' k, err k| ≤ (6/π)/T from ?_) using 2
  · congr 1; field_simp; ring
  rw [abs_mul,abs_of_pos (by positivity : 0 < 4/π)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4/π)).trans_eq (by ring)
end Leb

