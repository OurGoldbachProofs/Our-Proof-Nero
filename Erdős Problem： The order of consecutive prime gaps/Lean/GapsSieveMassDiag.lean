import GapsSieveBounds
import GapsSievePairSupport
import GapsSieveVarTail
open Finset Filter
namespace Gaps.Sieve
theorem diag_y {K W N : ℕ} (hN : 1 < N) (hv : VarEstimates K N W) :
    0.99 * varD W N K ^ K ≤ diag W N (y N (K:=K)) ∧
    diag W N (y N (K:=K)) ≤ varD W N K ^ K := by
  let s := support W ⌊(N:ℝ)^(1/20:ℝ)⌋₊
  let f := fun a : ℕ => (a.totient:ℝ)⁻¹ * varG K (Real.log a / Real.log N)^2
  let B := Fintype.piFinset (fun _ : Fin K => s)
  have sub : B ⊆ box K W N := by
    have sm : ⌊(N:ℝ)^(1/20:ℝ)⌋₊ ≤ N := by
      apply Nat.floor_le_of_le
      simpa using Real.rpow_le_rpow_of_exponent_le
        (show (1:ℝ) ≤ N by exact_mod_cast hN.le) (show (1/20:ℝ) ≤ 1 by norm_num)
    intro d hd
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨ha,hs⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hd i)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp ha).1,(mem_Icc.mp ha).2.trans sm⟩,hs⟩
  have eq : diag W N (y N (K:=K)) =
      ∑ d ∈ B, taper (∑ i, Real.log (d i) / Real.log N)^2 * ∏ i, f (d i) := by
    unfold diag
    rw [← sum_subset sub (f := fun d => y N d ^ 2 * ∏ i, ((d i).totient:ℝ)⁻¹) (by
      intro d hd hn
      have z : y N d = 0 := by
        by_contra nz
        apply hn
        refine Fintype.mem_piFinset.mpr fun i => ?_
        obtain ⟨ha,hs⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hd i)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp ha).1,pair_coord_bound hN hd nz i⟩,hs⟩
      simp [z])]
    apply sum_congr rfl
    intro d _
    simp only [f,y,mul_pow,prod_mul_distrib,prod_pow]
    ring
  rw [eq]
  have nf (d : Fin K → ℕ) : 0 ≤ ∏ i, f (d i) := by unfold f; positivity
  constructor
  · rw [show (0.99:ℝ) = 99/100 by norm_num]
    apply le_trans (hv.concentrated (le_refl K))
    apply sum_le_sum
    intro d _
    split
    next hd =>
      have t : taper (∑ i, Real.log (d i) / Real.log N) = 1 := by
        unfold taper
        rw [min_eq_left ((le_div_iff₀ (by norm_num : (0:ℝ) < 1/20-1/32)).mpr (by linarith)),
          max_eq_right zero_le_one]
      rw [t,one_pow,one_mul]
    exact mul_nonneg (sq_nonneg _) (nf d)
  · calc
      _ ≤ ∑ d ∈ B, ∏ i, f (d i) := by
        apply sum_le_sum
        intro d _
        apply mul_le_of_le_one_left (nf d)
        exact pow_le_one₀ (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))
      _ = _ := by
        unfold B
        rw [sum_prod_piFinset s (fun (_ : Fin K) a => f a),prod_const,card_univ,Fintype.card_fin]
        rfl
#print axioms diag_y
end Gaps.Sieve
