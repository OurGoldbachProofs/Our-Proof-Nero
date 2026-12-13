import GapsFixedPower
import GapsBase
namespace Gaps.Fixed
open Finset

theorem sep {k K : ℕ} {e U : Fin K → ℕ} {R : ℝ} (dom : Dominates R e U)
    (he : Function.Injective e) {f : Fin (k+1) → Fin K} (hf : StrictMono f) :
    Gaps.Separated R (fun i : Fin k => U (f i.succ) - U (f i.castSucc)) := by
  intro i j hij
  have inc (a : Fin k) : f a.castSucc < f a.succ := hf (show a.val < a.val + 1 from Nat.lt_succ_self _)
  have peak (a : Fin k) := exists_max_image (Ico (f a.castSucc) (f a.succ)) e
    ⟨_,mem_Ico.mpr ⟨le_rfl,inc a⟩⟩
  obtain ⟨x,hx,px⟩ := peak i
  obtain ⟨y,hy,py⟩ := peak j
  obtain ⟨xa,xb⟩ := mem_Ico.mp hx
  obtain ⟨ya,yb⟩ := mem_Ico.mp hy
  have ne : e x ≠ e y := by
    intro eq
    have eq' := he eq
    rcases lt_or_gt_of_ne hij with lt | gt
    · have := hf.monotone (show i.succ ≤ j.castSucc from lt)
      omega
    · have := hf.monotone (show j.succ ≤ i.castSucc from gt)
      omega
  rcases lt_or_gt_of_ne ne with h | h
  · left
    rw [mul_comm]
    exact dom.larger _ _ _ _ _ (inc i) ya yb fun z ha hb =>
      lt_of_le_of_lt (px z (mem_Ico.mpr ⟨ha,hb⟩)) h
  · right
    rw [mul_comm]
    exact dom.larger _ _ _ _ _ (inc j) xa xb fun z ha hb =>
      lt_of_le_of_lt (py z (mem_Ico.mpr ⟨ha,hb⟩)) h

#print axioms sep
end Gaps.Fixed
