import GapsSievePairBase
import GapsSievePairSwap
import GapsSieveSingleFold
open Finset
namespace Gaps.Sieve

theorem pair_cut_norm {W N : ℕ} (hN : 1 < N)
    (hpos : 0 < mass W ⌊(N:ℝ)^(1/5:ℝ)⌋₊) :
    (∑ a ∈ support W N, pairCut W N a * (a.totient:ℝ)⁻¹) = 1 := by
  have h : ⌊(N:ℝ)^(1/5:ℝ)⌋₊ ≤ N := by
    apply Nat.floor_le_of_le
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ N by exact_mod_cast hN.le) (show (1/5:ℝ) ≤ 1 by norm_num)
  have he : (support W N).filter (fun a => a ≤ ⌊(N:ℝ)^(1/5:ℝ)⌋₊) =
      support W ⌊(N:ℝ)^(1/5:ℝ)⌋₊ := by
    ext d
    simp only [support,mem_filter,mem_Icc]
    grind
  simp only [pairCut,ite_mul,zero_mul,← sum_filter,he,← mul_sum]
  exact inv_mul_cancel₀ hpos.ne'

theorem pair_poly {K W N : ℕ} {i j : Fin K} (hne : i ≠ j) (hN : 1 < N)
    (hpos : 0 < mass W ⌊(N:ℝ)^(1/5:ℝ)⌋₊) (H : Fin K → ℕ) (n : ℕ)
    (hn : N < n) (hi : (n+H i).Prime) (hj : (n+H j).Prime) :
    poly W N H (pairCoeff W N i j) n = poly W N H (y N) n := by
  have entry : ∀ a ∈ support W N, ∀ h : ℕ, Nat.Prime (n+h) →
      (∏ p ∈ a.primeFactors, crtEntry p h n) = (a.totient:ℝ)⁻¹ := by
    intro a ha h hp
    obtain ⟨hb,hsf,_⟩ := mem_filter.mp ha
    exact crtEntry_prime hsf (lt_of_le_of_lt (mem_Icc.mp hb).2 hn) hp
  let F := fun (d : Fin K → ℕ) (u v : ℕ) =>
    y N d * crtFactor H d n * (pairCut W N u * (u.totient:ℝ)⁻¹) *
      (pairCut W N v * (v.totient:ℝ)⁻¹)
  have norm : (∑ d ∈ box K W N, ∑ u ∈ support W N, ∑ v ∈ support W N, F d u v) =
      poly W N H (y N) n := by
    simp only [F,← mul_sum,pair_cut_norm hN hpos,mul_one,poly]
  rw [← norm]
  unfold poly box
  rw [sum_pair_swap hne (support W N) F]
  apply sum_congr rfl
  intro d hd
  simp only [pairCoeff,mul_sum,sum_mul]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  have e := crtFactor_pair_swap hne H d n u v
  rw [entry _ (Fintype.mem_piFinset.mp hd i) _ hi,
    entry _ (Fintype.mem_piFinset.mp hd j) _ hj,
    entry _ hu _ hi, entry _ hv _ hj] at e
  unfold F
  linear_combination -pairCut W N (d i) * pairCut W N (d j) *
    y N (Function.update (Function.update d i u) j v) * e
#print axioms pair_poly
end Gaps.Sieve
