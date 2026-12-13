import GapsSieveSingleDiag
import GapsSieveSingleSupport
import GapsSieveSingleError
import GapsSieveMassScale
import GapsSieveQuad
open Finset Filter
namespace Gaps.Sieve
theorem single_prime {k m : ℕ} (hk : 1 ≤ k) (hm : 0 < m)
    (hmk : 191 * (m:ℝ) ≤ Real.log (k+1))
    (bv : ∀ B : ℕ, ∀ᶠ N : ℕ in atTop,
      ∑ q ∈ Icc 1 ⌊(N:ℝ) ^ (1 / 3 : ℝ)⌋₊, crtError N q ≤ (N:ℝ) / (Real.log N)^B)
    (pnt : ∀ᶠ N : ℕ in atTop,
      0.999*(N:ℝ)/Real.log N ≤ (Nat.primeCounting (2*N):ℝ) - Nat.primeCounting N) :
    ∃ w : ℕ, ∀ A : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (W b : ℕ) (H : Fin (k+1)→ℕ),
      Good w W N H → (W:ℝ) ≤ Real.log N ^ A → (W:ℝ) ≤ (N:ℝ)^(0.1:ℝ) →
      VarEstimates (k+1) N W → ∀ i, (b+H i).Coprime W →
      2.7*((m:ℝ)/(k+1))*(N/(W:ℝ))*varD W N (k+1)^(k+1) ≤
        ∑ n ∈ Ioc N (2*N), if n ≡ b [MOD W] ∧ (n+H i).Prime then raw W N H n else 0 := by
  have ha : 0 < varA (k+1) := by
    have hl := Real.log_pos (show (1:ℝ) < ↑(k+1) by exact_mod_cast (by omega : 1 < k+1))
    unfold varA
    positivity
  have hr : 0 < (m:ℝ)/(k+1) := by positivity
  obtain ⟨ε,he,he'⟩ : ∃ ε : ℝ, 0 < ε ∧
      ε*(3*varA (k+1))^(k+1)*4 ≤ 0.02*((m:ℝ)/(k+1)) := by
    refine ⟨0.02*((m:ℝ)/(k+1)) / ((3*varA (k+1))^(k+1)*4),by positivity,?_⟩
    rw [mul_assoc]
    exact (div_mul_cancel₀ _ (by positivity)).le
  obtain ⟨w,hq⟩ := quad_prime k bv he
  refine ⟨w,fun A => ?_⟩
  filter_upwards [hq (A+1),pnt,eventually_gt_atTop 1,mass_scale (k+1) A,
    single_error (α:=varA (k+1)) hr A] with N hq' hP hn hscale herr
  intro W b H good hw hsmall hv i hc
  obtain ⟨hg,hinj⟩ := single_good good i
  obtain ⟨hM,hD,_⟩ := hscale W good.pos hw hv
  have hu : 0 ≤ mass W N := sum_nonneg fun _ _ => by positivity
  have eq := hq' W b (H i) _ hg hsmall (good.bound i) hc hinj (mass W N)
    (singleY k W N i) hu (fun _ => single_abs hn i) (fun _ => single_nonzero hn)
  have hnon : 0 ≤ ((Nat.primeCounting (2*N):ℝ) - Nat.primeCounting N)/W.totient :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.monotone_primeCounting (show N ≤ 2*N by omega))) (by positivity)
  refine le_trans (single_scalar hD ha hu hnon (by positivity) (by positivity) hr.le hM hv.upper
    (single_scale good.pos hn hP) he he' (herr W good.pos hw) hk ?_ eq) ?_
  · rw [← mul_div_assoc]
    exact single_diag hn i hv hmk
  · apply le_of_eq
    apply sum_congr rfl
    intro n hn'
    split_ifs with h
    · rw [raw,single_fold W N H i (mem_Ioc.mp hn').1 h.2]
    · rfl
#print axioms single_prime
end Gaps.Sieve
