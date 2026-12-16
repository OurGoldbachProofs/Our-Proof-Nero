import Q484.Spectral.SweepProbeDirect
import Q484.Spectral.SweepGrid

namespace Q484.Spectral
open Real Finset
open scoped Classical

theorem gridProbeAllowance {r R : ℕ} {l u : ℝ} (p : GridProfile r R l u)
    (D H aug : (Fin r → Fin R) → ℝ) (M A L W : ℝ)
    (hR : 0 < R) (ha : M ≤ A) (hL : 0 ≤ L)
    (hd : ∀ c, 0 ≤ D c) (hδ : ∀ c, D c = W - H c)
    (selector : ∀ c, aug c ≤ ((p.val c 0).val : ℝ) * (M + D c) +
      ((p.val c 1).val + (p.val c 2).val : ℝ) * (A + D c) +
      (L + D c) * (log ((sweepLocalWords (Fin (R^3)) (p.val c)).card : ℝ) / log 2) +
      3 * (Fintype.card (Fin (R^3)) : ℝ) * H c) :
    ∑ c, aug c / R ≤ gridAllowance r R (M+3*W) (A-M) L l u 0 0 p := by
  letI : NeZero R := ⟨hR.ne'⟩
  have h := sweepProbeDirect p D H aug R r M A L W (by simp) (by simp)
    hR ha hL hd hδ selector
  refine h.2.2.trans (le_of_eq ?_)
  unfold gridAllowance gridCorrection
  ring

end Q484.Spectral
