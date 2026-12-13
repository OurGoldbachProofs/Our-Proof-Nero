import Mathlib
open Real Filter
noncomputable section
namespace Leb

private def gridTerm (s : ℝ) (k : ℕ) :=
  (1-Real.cos (2*((k:ℝ)+1)*s)) / ((2*((k:ℝ)+1))^2-1)

private theorem gridStep (s : ℝ) (k : ℕ) :
    |gridTerm s k| ≤ 1 / (2*(k:ℝ)+1) - 1 / (2*((k:ℝ)+1)+1) := by
  have pos : 0 < (2 * ((k:ℝ) + 1))^2 - 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  unfold gridTerm
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) pos.le)]
  apply le_trans (div_le_div_of_nonneg_right
    (show 1 - Real.cos (2*((k:ℝ)+1)*s) ≤ 2 by linarith [Real.neg_one_le_cos (2*((k:ℝ)+1)*s)]) pos.le)
  apply le_of_eq
  rw [show (2 * ((k:ℝ) + 1))^2 - 1 = (2*(k:ℝ)+1)*(2*((k:ℝ)+1)+1) by ring]
  field_simp
  ring

private theorem gridTail (s : ℝ) (hs : HasSum (gridTerm s) (π/4*|Real.sin s|)) (m : ℕ) :
    |(∑ k ∈ Finset.range m, gridTerm s k) - π/4*(|Real.sin s|)| ≤ 1 / (2*(m:ℝ)+1) := by
  have bound (N : ℕ) (h : m ≤ N) :
      |(∑ k ∈ Finset.range m, gridTerm s k) - (∑ k ∈ Finset.range N, gridTerm s k)| ≤
        1 / (2*(m:ℝ)+1) - 1 / (2*(N:ℝ)+1) := by
    induction N, h using Nat.le_induction with
    | base => simp
    | succ N _ ih =>
      rw [Finset.sum_range_succ, ← sub_sub, Nat.cast_succ]
      refine (abs_sub _ _).trans ?_
      linarith [gridStep s N]
  apply le_of_tendsto ((tendsto_const_nhds.sub hs.tendsto_sum_nat).abs)
  filter_upwards [eventually_ge_atTop m] with N h
  exact (bound N h).trans (sub_le_self _ (by positivity))

theorem grid_sin_of_series (series : ∀ y : ℝ, HasSum
    (fun k : ℕ => (1-Real.cos (2*((k:ℝ)+1)*y)) / ((2*((k:ℝ)+1))^2-1)) (π/4*|Real.sin y|))
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ α : Type, ∃ _ : Fintype α, ∃ k : α → ℤ, ∃ c : α → ℂ,
      (∀ i, |k i| ≤ (n:ℤ)) ∧ ∀ s : ℝ,
        ‖(∑ i, c i * Complex.exp ((k i:ℂ) * s * Complex.I)) - ((|Real.sin s|:ℝ):ℂ)‖ ≤ 4/n := by
  let k : Fin (n/2) × Fin 3 → ℤ := fun j =>
    if j.2 = 0 then 0 else if j.2 = 1 then 2*((j.1.val:ℤ)+1) else -(2*((j.1.val:ℤ)+1))
  let c : Fin (n/2) × Fin 3 → ℂ := fun j =>
    (4/(π:ℂ)) * (if j.2 = 0 then 1 else -1/2) / ((2*((j.1.val:ℂ)+1))^2-1)
  refine ⟨Fin (n/2) × Fin 3,inferInstance,k,c,?_,?_⟩
  · rintro ⟨i,j⟩
    have h := i.isLt
    simp only [k,abs_le]
    split_ifs <;> omega
  intro s
  have eq : (∑ i, c i * Complex.exp ((k i:ℂ) * s * Complex.I)) =
      ((4 / π * (∑ j ∈ Finset.range (n/2), gridTerm s j) : ℝ):ℂ) := by
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Fin.sum_univ_three,c,k,gridTerm,Complex.ofReal_cos,Complex.cos]
    <;> ring
  rw [eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hp := Real.pi_pos
  rw [show 4 / π * (∑ j ∈ Finset.range (n/2), gridTerm s j) - |Real.sin s| =
      (4 / π) * ((∑ j ∈ Finset.range (n/2), gridTerm s j) - π/4*|Real.sin s|) by field_simp,
      abs_mul,abs_of_pos (show 0 < 4 / π by positivity)]
  apply (mul_le_mul_of_nonneg_left (gridTail s (series s) (n/2)) (by positivity : 0 ≤ 4 / π)).trans
  have a : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  have b : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact (mul_le_mul (div_le_self (by norm_num) (by linarith [Real.pi_gt_three] : 1 ≤ π))
    (one_div_le_one_div_of_le b a) (by positivity) (by norm_num)).trans_eq (by ring)
#print axioms grid_sin_of_series
end Leb
