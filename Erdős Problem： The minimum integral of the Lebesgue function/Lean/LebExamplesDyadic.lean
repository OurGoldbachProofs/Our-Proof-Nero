import LebExamples
open Real MeasureTheory Filter
open scoped Real BigOperators Topology
noncomputable section
namespace Leb.Examples

theorem minimum_one : minimum 1 = 2 := by
  have h : (2 : ℝ) ∈ {u | ∃ x : Fin 1 → ℝ, Good x ∧ integral x = u} := by
    refine ⟨fun _ => 0, ⟨fun i j _ => Subsingleton.elim i j, by simp⟩, ?_⟩
    have he : lebesgue (fun _ : Fin 1 => (0:ℝ)) = fun _ => (1:ℝ) := by
      funext t
      simp [lebesgue, basis]
    rw [integral,he,intervalIntegral.integral_const,smul_eq_mul]
    norm_num
  have lb : ∀ u ∈ {u : ℝ | ∃ x : Fin 1 → ℝ, Good x ∧ integral x = u}, 2 ≤ u := by
    rintro _ ⟨x,hx,rfl⟩
    exact two_le_integral (by decide) hx.1
  exact le_antisymm (csInf_le ⟨2,lb⟩ h) (le_csInf ⟨_,h⟩ lb)

theorem doubling_value : 0.56175 < 8 * Real.log 2 / π^2 ∧ 8 * Real.log 2 / π^2 < 0.56185 := by
  have hl := pow_lt_pow_left₀ Real.pi_gt_d6 (by norm_num) (by decide : (2:ℕ) ≠ 0)
  have hu := pow_lt_pow_left₀ Real.pi_lt_d6 Real.pi_pos.le (by decide : (2:ℕ) ≠ 0)
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private def remainder (m : ℕ) :=
  minimum (2^m) - (8 * Real.log 2 / π^2 * m + constant)

variable (asymptotic : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |minimum n - mainTerm n| ≤ C * rate n)
include asymptotic

theorem dyadic_expansion :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      |minimum (2^m) - (8 * Real.log 2 / π^2 * m + constant)| ≤ C * (m^2 * (1/2:ℝ)^m) := by
  obtain ⟨C,h⟩ := asymptotic
  refine ⟨|C| * Real.log 2 ^ 2, by positivity, ?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)).eventually h]
    with m hm
  change |minimum (2^m) - mainTerm (2^m)| ≤ C * rate (2^m) at hm
  have h' := hm.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (show 0 ≤ rate (2^m) by unfold rate; positivity))
  unfold mainTerm rate at h'
  rw [Nat.cast_pow,Nat.cast_ofNat, Real.log_pow] at h'
  rw [one_div,inv_pow]
  convert h' using 1 <;> ring_nf

theorem dyadic_increments :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      |minimum (2^(m+1)) - minimum (2^m) - 8 * Real.log 2 / π^2| ≤
        C * (m^2 * (1/2:ℝ)^m) := by
  obtain ⟨C,cp,h⟩ := dyadic_expansion asymptotic
  refine ⟨3*C, by positivity, ?_⟩
  filter_upwards [h,(tendsto_add_atTop_nat 1).eventually h,eventually_ge_atTop 1]
    with m h0 h1 hm
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have inc : minimum (2^(m+1)) - minimum (2^m) - 8 * Real.log 2 / π^2 =
      remainder (m+1) - remainder m := by unfold remainder; push_cast; ring
  rw [inc]
  apply (abs_sub _ _).trans
  apply (add_le_add h1 h0).trans
  have hd : ((m:ℝ)+1)^2 ≤ (2*(m:ℝ))^2 := by gcongr; linarith
  have hh := mul_le_mul_of_nonneg_right hd (show 0 ≤ C*(1/2:ℝ)^m by positivity)
  push_cast
  rw [pow_succ (1/2 : ℝ)]
  nlinarith only [hh]

private theorem remainder_summable : Summable remainder := by
  obtain ⟨C,_,h⟩ := dyadic_expansion asymptotic
  have hs := summable_pow_mul_geometric_of_norm_lt_one 2
    (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  exact Summable.of_norm_bounded_eventually_nat (hs.mul_left C)
    (by simpa only [Real.norm_eq_abs, remainder] using h)

theorem dyadic_tendsto : Tendsto (fun m : ℕ => minimum (2^(m+1)) - minimum (2^m))
    atTop (𝓝 (8 * Real.log 2 / π^2)) := by
  have h := (remainder_summable asymptotic).tendsto_atTop_zero
  have hl := ((h.comp (tendsto_add_atTop_nat 1)).sub h).add
    (tendsto_const_nhds (x := 8 * Real.log 2 / π^2))
  rw [sub_zero,zero_add] at hl
  refine hl.congr' (Eventually.of_forall fun m => ?_)
  simp only [Function.comp_apply, remainder, Nat.cast_add, Nat.cast_one]
  ring

theorem dyadic_sum :
    HasSum (fun m : ℕ => minimum (2^(m+1)) - minimum (2^m) - 8 * Real.log 2 / π^2)
      (constant - 2) := by
  have hs := remainder_summable asymptotic
  have hn := ((summable_nat_add_iff 1).mpr hs).sub hs
  have he : (fun m : ℕ => minimum (2^(m+1)) - minimum (2^m) - 8 * Real.log 2 / π^2) =
      (fun m => remainder (m+1) - remainder m) := by
    funext m
    unfold remainder
    push_cast
    ring
  rw [he,hasSum_iff_tendsto_nat_of_summable_norm hn.norm]
  simp_rw [Finset.sum_range_sub remainder]
  have hl := hs.tendsto_atTop_zero.sub (tendsto_const_nhds (x := remainder 0))
  rwa [show (0:ℝ) - remainder 0 = constant - 2 by simp [remainder,minimum_one]] at hl

#print axioms minimum_one
#print axioms doubling_value
#print axioms dyadic_expansion
#print axioms dyadic_increments
#print axioms dyadic_tendsto
#print axioms dyadic_sum
end Leb.Examples
