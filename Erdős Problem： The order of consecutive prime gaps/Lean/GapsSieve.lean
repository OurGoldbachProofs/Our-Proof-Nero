import GapsSieveJoin
import GapsSieveSingle
import GapsSieveMass
import GapsSievePairUpper
open Finset Filter
namespace Gaps.Sieve
theorem sieve_moments_for {K m : ℕ} (hk : 3 ≤ K) (hm : 0 < m) (hmK : m ≤ K)
    (hm1 : 191*(m:ℝ) ≤ Real.log K) (hm2 : Real.log K ≤ 193*(m:ℝ))
    (hv : ∀ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → (W:ℝ) ≤ (N:ℝ)^C → VarEstimates K N W)
    (bv : ∀ B : ℕ, ∀ᶠ N : ℕ in atTop,
      ∑ q ∈ Icc 1 ⌊(N:ℝ) ^ (1 / 3 : ℝ)⌋₊, crtError N q ≤ (N:ℝ) / (Real.log N)^B)
    (pnt : ∀ᶠ N : ℕ in atTop, 0.999*(N:ℝ)/Real.log N ≤
      (Nat.primeCounting (2*N):ℝ) - Nat.primeCounting N) :
    ∃ w : ℕ, ∃ c C : ℝ, 0<c ∧ 0<C ∧ ClassEstimate m K w c C := by
  cases K with
  | zero => omega
  | succ k =>
    have hk' : 0 < k := by omega
    have ha : 0 < varA (k+1) := by
      have hl := Real.log_pos (show (1:ℝ) < ↑(k+1) by exact_mod_cast (by omega : 1 < k+1))
      unfold varA
      positivity
    obtain ⟨w₁,h₁⟩ := mass_bounds _ hk
    obtain ⟨w₂,h₂⟩ := single_prime (k := k) hk' hm (by simpa using hm1) bv pnt
    obtain ⟨w₃,h₃⟩ := pair_upper _ _ hm hm2 hk
    obtain ⟨c,hc,_,w₄,h₄⟩ := rough_loss (k+1)
      (show 0 < 0.01*((m:ℝ)/(↑(k+1):ℝ))/(2*varA (k+1))^(k+1) by positivity)
    obtain ⟨C,hC,h₅⟩ := rough_abs (k+1) hc
    refine ⟨w₁+w₂+w₃+w₄,c,2*C^2*(2*varA (k+1))^(k+1),hc,by positivity,?_⟩
    intro A
    filter_upwards [h₁ A,h₂ A,h₃,h₄ A,h₅ A,hv 0.01,crt_log_pow A (δ := 0.01) (by norm_num),
      eventually_gt_atTop 1] with N a d e f g h j hn
    intro W b H good hw cop
    have le : (W:ℝ) ≤ (N:ℝ)^(0.01:ℝ) := hw.trans ((pow_le_pow_left₀
      (Real.log_natCast_nonneg _) (by linarith : Real.log N ≤ 1 + Real.log N) A).trans j)
    have le' := le.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hn.le : (1:ℝ) ≤ N) (show (0.01:ℝ) ≤ 0.1 by norm_num))
    have var := h W good.pos le
    obtain ⟨lower,upper⟩ := a W b H (good.lower (by omega)) hw var
    refine sieve_combine hm hmK (by omega) good.pos var hC lower upper ?_
      (e W b H (good.lower (by omega)) le var)
      (f W b H hw (good.lower (by omega)) cop) (fun n hn => g _ W H n hw good hn)
    intro i
    simpa only [Nat.cast_add,Nat.cast_one] using d W b H (good.lower (by omega)) hw le' var i (cop i)
#print axioms sieve_moments_for
end Gaps.Sieve
