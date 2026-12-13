import GapsSieveMassScale
import GapsSieveMassDiag
import GapsSieveQuad
open Finset Filter
namespace Gaps.Sieve
theorem mass_bounds (K : ℕ) (hK : 3 ≤ K) :
    ∃ w : ℕ, ∀ A : ℕ, ∀ᶠ N : ℕ in atTop, ∀ W b : ℕ, ∀ H : Fin K → ℕ,
    Good w W N H → (W:ℝ) ≤ Real.log N ^ A → VarEstimates K N W →
    0.98 * (N/(W:ℝ)) * varD W N K ^ K ≤
      (∑ n ∈ Ioc N (2*N), if n ≡ b [MOD W] then raw W N H n else 0) ∧
    (∑ n ∈ Ioc N (2*N), if n ≡ b [MOD W] then raw W N H n else 0) ≤
      1.01 * (N/(W:ℝ)) * varD W N K ^ K := by
  have hk : 1 < (K:ℝ) := by exact_mod_cast (by omega : 1 < K)
  have ha : 0 < varA K := by
    unfold varA
    have := Real.log_pos hk
    positivity
  obtain ⟨w, hw⟩ := quad_plain K (show 0 < (0.005:ℝ) / (3*varA K)^K by positivity)
  refine ⟨w, fun A => ?_⟩
  filter_upwards [hw,mass_scale K A,eventually_gt_atTop 1] with N h hs hn
  intro W b H hg hb hv
  obtain ⟨hm,hd,he⟩ := hs W hg.pos hb hv
  have ht := h W b H hg 1 (y N) zero_le_one (fun _ hd => y_abs hn hd)
    (fun d hd ne => (y_nonzero hn hd ne).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.le) (by norm_num)))
  rw [one_pow,one_mul] at ht
  have hmass : 0.005 / (3*varA K)^K * mass W N ^ K ≤ 0.005 * varD W N K ^ K := by
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show 0 ≤ mass W N by unfold mass; positivity) hm K) (by positivity))
    rw [mul_pow]
    field_simp
    simp only [mul_pow, le_refl]
  have sc : 0 ≤ (N/(W:ℝ)) := by positivity
  have e := abs_le.mp ht
  have z := mul_le_mul_of_nonneg_left (one_le_pow₀ hd (n := K)) sc
  have u := mul_le_mul_of_nonneg_left hmass sc
  have l := mul_le_mul_of_nonneg_left (diag_y hn hv).1 sc
  have r := mul_le_mul_of_nonneg_left (diag_y hn hv).2 sc
  unfold raw
  constructor <;> linarith only [he, e.1, e.2, z, u, l, r]
#print axioms mass_bounds
end Gaps.Sieve
