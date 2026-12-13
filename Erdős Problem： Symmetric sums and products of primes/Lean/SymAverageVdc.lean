import Mathlib
open Finset Filter Topology
namespace Sym.Average
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem shifted (a : ℕ → H) (B : ℝ) (bound : ∀ n, ‖a n‖ ≤ B) (j : ℕ) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ • (∑ n ∈ range N, a (n+j)) -
      (N : ℂ)⁻¹ • (∑ n ∈ range N, a n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (2*j*B)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2*(j:ℝ)*B)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) h
  rw [← smul_sub,norm_smul,norm_inv,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e := sum_range_add a j N
  rw [Nat.add_comm j N, sum_range_add a N j] at e
  simp only [Nat.add_comm j, Nat.add_comm N] at e
  have aux (k : ℕ) : ‖∑ n ∈ range j, a (n+k)‖ ≤ j*B := by
    simpa using (norm_sum_le _ (fun n => a (n+k))).trans
      (sum_le_sum (s := range j) (fun n _ => bound (n+k)))
  rw [show (∑ n ∈ range N, a (n+j)) - (∑ n ∈ range N, a n) =
        (∑ n ∈ range j, a (n+N)) - (∑ n ∈ range j, a n) by
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ (∑ n ∈ range j, a n),← e,add_comm])]
  have b := aux 0
  simp only [Nat.add_zero] at b
  exact (norm_sub_le _ _).trans (by linarith [aux N])

private theorem shifted_corr (a : ℕ → H) (c : ℕ → ℂ) (B : ℝ)
    (bound : ∀ n, ‖a n‖ ≤ B)
    (corr : ∀ j, Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N,
      inner ℂ (a (n+j)) (a n)) atTop (𝓝 (c j)))
    {i k : ℕ} (hi : i ≤ k) :
    Tendsto (fun N : ℕ => ‖(N : ℂ)⁻¹ * ∑ n ∈ range N,
      inner ℂ (a (n+k)) (a (n+i))‖) atTop (𝓝 ‖c (k-i)‖) := by
  have b : 0 ≤ B := (norm_nonneg _).trans (bound 0)
  have s := shifted (fun n => inner ℂ (a (n+(k-i))) (a n)) (B*B)
    (fun n => (norm_inner_le_norm _ _).trans
      (mul_le_mul (bound _) (bound _) (norm_nonneg _) b)) i
  simp only [smul_eq_mul, Nat.add_assoc, Nat.add_sub_of_le hi] at s
  simpa only [sub_add_cancel,zero_add] using (s.add (corr (k-i))).norm

private def block (a : ℕ → H) (k n : ℕ) := ∑ j ∈ range k, a (n+j)
private theorem jensen (a : ℕ → H) (N : ℕ) :
    ‖(N : ℂ)⁻¹ • ∑ n ∈ range N, a n‖ ^ 2 ≤
      (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  rw [norm_smul,norm_inv,Complex.norm_natCast,mul_pow]
  by_cases hn : N = 0
  · simp [hn]
  have hp : 0 < (N : ℝ) := by positivity
  have h := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ)) (fun n => ‖a n‖)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at h
  calc
    _ ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ∑ n ∈ range N, ‖a n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h)
        (by positivity)
    _ = _ := by field_simp

private theorem energy (a : ℕ → H) (c : ℕ → ℂ) (B : ℝ)
    (bound : ∀ n, ‖a n‖ ≤ B)
    (corr : ∀ j, Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N,
      inner ℂ (a (n+j)) (a n)) atTop (𝓝 (c j)))
    (L k : ℕ) (hk : k ≤ L) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖block a k n‖ ^ 2 ≤
      k * (B^2 + 2 * ((∑ j ∈ range L, ‖c j‖)+1)) := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    have sm := tendsto_finsetSum (range k) (fun i hi =>
      shifted_corr a c B bound corr (mem_range.mp hi).le)
    have le : (∑ i ∈ range k, ‖c (k-i)‖) ≤ ∑ j ∈ range L, ‖c j‖ := by
      calc
        _ ≤ ∑ i ∈ range (k+1), ‖c (k-i)‖ := by
          rw [sum_range_succ]; exact le_add_of_nonneg_right (norm_nonneg _)
        _ = ∑ i ∈ range (k+1), ‖c i‖ := by
          simpa using sum_range_reflect (fun i => ‖c i‖) (k+1)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _ => norm_nonneg _)
    filter_upwards [ih (by omega),sm.eventually (gt_mem_nhds
      (lt_add_of_le_of_pos le zero_lt_one)),eventually_gt_atTop 0] with N prev next' hn
    have hn' : (0:ℝ) < N := by exact_mod_cast hn
    have diag : (N : ℝ)⁻¹ * (∑ n ∈ range N, ‖a (n+k)‖^2) ≤ B^2 := by
      rw [inv_mul_le_iff₀ hn']
      simpa using sum_le_sum (s := range N) (fun n _ =>
        pow_le_pow_left₀ (norm_nonneg _) (bound (n+k)) 2)
    have cross : (N : ℝ)⁻¹ * (∑ n ∈ range N, (inner ℂ (a (n+k)) (block a k n)).re) ≤
        (∑ j ∈ range L, ‖c j‖)+1 := by
      simp only [block,inner_sum,Complex.re_sum]
      rw [sum_comm,mul_sum]
      refine le_trans (sum_le_sum ?_) next'.le
      intro i _
      rw [← Complex.re_sum,norm_mul,norm_inv,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity)
    simp only [show ∀ n, block a (k+1) n = a (n+k) + block a k n from
      fun n => by rw [block,sum_range_succ,add_comm]; rfl, norm_add_sq (𝕜 := ℂ),
      RCLike.re_to_complex,sum_add_distrib,← mul_sum,Nat.cast_succ]
    linarith

theorem vdc (a : ℕ → H) (c : ℕ → ℂ) (B : ℝ)
    (bound : ∀ n, ‖a n‖ ≤ B)
    (corr : ∀ j, Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N,
      inner ℂ (a (n+j)) (a n)) atTop (𝓝 (c j)))
    (small : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ j ∈ range N, ‖c j‖)
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ • ∑ n ∈ range N, a n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have h : Tendsto (fun L : ℕ => (L : ℝ)⁻¹ * (B^2+2*((∑ j ∈ range L, ‖c j‖)+1)))
      atTop (𝓝 0) := by
    have u : Tendsto (fun L : ℕ => (L : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have t := (u.mul_const (B^2+2)).add (small.const_mul 2)
    simp only [zero_mul,mul_zero,add_zero] at t
    exact t.congr' (Eventually.of_forall fun _ => by ring)
  obtain ⟨L,hL,hε⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (h.eventually (gt_mem_nhds (show (0:ℝ) < (ε/2)^2 by positivity)))).exists
  have lp : 0 < (L:ℝ) := by exact_mod_cast hL
  rw [inv_mul_lt_iff₀ lp] at hε
  have shiftSum := tendsto_finsetSum (range L) (fun j _ => shifted a B bound j)
  rw [sum_const_zero,Metric.tendsto_nhds] at shiftSum
  filter_upwards [energy a c B bound corr L L le_rfl,
    shiftSum (L*ε/2) (by positivity)] with N en sh
  have sq := (jensen (block a L) N).trans en
  have u : ‖(N:ℂ)⁻¹ • ∑ n ∈ range N, block a L n‖ < L*ε/2 := by
    have z := sq.trans_lt (mul_lt_mul_of_pos_left hε lp)
    by_contra! bad
    have q := pow_le_pow_left₀ (by positivity) bad 2
    linarith only [q,z]
  rw [dist_zero_right,sum_sub_distrib,← Finset.smul_sum,Finset.sum_comm,
    sum_const,card_range,← Nat.cast_smul_eq_nsmul ℂ] at sh
  rw [dist_zero_right]
  apply lt_of_mul_lt_mul_left _ lp.le
  rw [← Complex.norm_natCast (n := L),← norm_smul]
  exact (norm_le_norm_sub_add _ ((N:ℂ)⁻¹ • ∑ n ∈ range N, block a L n)).trans_lt
    (by rw [norm_sub_rev]; exact (add_lt_add sh u).trans_eq (by rw [Complex.norm_natCast]; ring))

#print axioms vdc
end Sym.Average
