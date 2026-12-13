import GapsSieveQuad
import GapsSievePair
open Finset Filter
namespace Gaps.Sieve

theorem pair_upper (K m : ℕ) (hm : 0 < m) (hm' : Real.log K ≤ 193*m)
    (hK : 3 ≤ K) :
    ∃ w : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (W b : ℕ) (H : Fin K → ℕ),
      Good w W N H → (W:ℝ) ≤ (N:ℝ)^(0.01:ℝ) → VarEstimates K N W →
      ∀ i j, i ≠ j →
      (∑ n ∈ Ioc N (2*N), if n ≡ b [MOD W] ∧ (n+H i).Prime ∧ (n+H j).Prime
        then raw W N H n else 0) ≤ N/(W:ℝ) * (230*((m:ℝ)/K)^2 * varD W N K ^ K) := by
  obtain ⟨ε,he,err⟩ := pair_scale_error hK hm
  obtain ⟨w,q⟩ := quad_plain K he
  refine ⟨w,?_⟩
  filter_upwards [err,q,pair_mass_lower (C := 0.01),eventually_gt_atTop 1] with N a z l hn
  intro W b H g hW hv i j hij
  obtain ⟨f,le,sup,di,eq⟩ := pair_fold hij hn hv hm' (l W g.pos hW)
  have e := z W b H g 1 f zero_le_one le sup
  rw [one_pow,one_mul] at e
  refine le_trans (b := ∑ n ∈ Ioc N (2*N), if n ≡ b [MOD W] then poly W N H f n ^ 2 else 0) ?_ ?_
  · refine sum_le_sum fun n h => ?_
    split_ifs with ok c c
    · exact le_of_eq (by rw [eq H n (mem_Ioc.mp h).1 ok.2.1 ok.2.2,raw])
    · exact (c ok.1).elim
    · exact sq_nonneg _
    · exact le_rfl
  · have ee := (abs_le.mp e).2.trans (a W g.pos hW hv)
    have dd := mul_le_mul_of_nonneg_left di (show 0 ≤ (N:ℝ)/W by positivity)
    linarith only [dd,ee]
#print axioms pair_upper
end Gaps.Sieve
