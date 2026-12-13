import GapsReduction
import GapsSieveVar
import GapsSieveCRTResidue
import GapsBVInterface
import GapsPNT
import GapsAppPerm
open Finset Filter
namespace Gaps.Sieve

theorem class_estimates (hb : BombieriVinogradov)
    (build : ∀ {K m : ℕ}, 3 ≤ K → 0 < m → m ≤ K →
      191*(m:ℝ) ≤ Real.log K → Real.log K ≤ 193*(m:ℝ) →
      (∀ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → (W:ℝ) ≤ (N:ℝ)^C → VarEstimates K N W) →
      (∀ B : ℕ, ∀ᶠ N : ℕ in atTop,
        ∑ q ∈ Finset.Icc 1 ⌊(N:ℝ) ^ (1 / 3 : ℝ)⌋₊, crtError N q ≤ (N:ℝ) / (Real.log N)^B) →
      (∀ᶠ N : ℕ in atTop, 0.999*(N:ℝ)/Real.log N ≤
        (Nat.primeCounting (2*N):ℝ) - Nat.primeCounting N) →
      ∃ w : ℕ, ∃ c C : ℝ, 0<c ∧ 0<C ∧ ClassEstimate m K w c C) :
    Estimates := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp var_estimates
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 3] with m hm h3
  intro K lo hi
  have mpos : (3:ℝ) ≤ m := by exact_mod_cast h3
  have kpos : 0 < (K:ℝ) := by
    by_contra! bad
    have eq := le_antisymm bad (Nat.cast_nonneg K)
    rw [eq,Real.log_zero] at lo
    linarith
  have le : m ≤ K := by
    have hh := Real.log_le_sub_one_of_pos kpos
    exact_mod_cast (show (m:ℝ) ≤ K by linarith)
  apply build (h3.trans le) (by omega) le (by linarith) (by linarith)
    (hL K (hm.trans le)) _ (dyadic_pnt.mono fun _ hp => hp.1)
  exact bv_of_bv hb

#print axioms class_estimates
end Gaps.Sieve
