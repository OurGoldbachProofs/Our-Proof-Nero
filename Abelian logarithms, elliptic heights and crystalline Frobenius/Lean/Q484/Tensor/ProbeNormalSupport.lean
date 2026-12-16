import Q484.Tensor.ProbeRescale
import Q484.Spectral.SystemZero

namespace Q484.Tensor
open Q484.Spectral Real
noncomputable section
open scoped Classical

variable {S : Type} [Fintype S]

theorem probePlacedZero {J : Type} [Fintype J] (Q : OrdinarySystem S)
    (f : J → S) (Y : J → Type) [∀ i, Fintype (Y i)] :
    Q.placed f Y 0 = 0 := by
  unfold OrdinarySystem.placed
  exact Q.zero (incidenceBasis f Y)

theorem ProbeNormal.support {cost : ProbeGlobalCost} {x : S → ℝ × ℝ}
    {Q : OrdinarySystem S} {t : ℝ} (full : ProbeNormal cost x Q t)
    {I : Set S} [Fintype ↥I] {Q₀ : OrdinarySystem ↥I} {t₀ : ℝ}
    (small : ProbeNormal cost (fun i : ↥I => x i.val) Q₀ t₀)
    (Y : ↥I → Type) [∀ i, Fintype (Y i)] (X : (∀ i, Y i) → ℂ) :
    t * (log (Q.placed (fun i : ↥I => i.val) Y X) / log 2) =
      t₀ * (log (Q₀.value Y X) / log 2) := by
  by_cases hX : X = 0
  · subst X
    rw [probePlacedZero, Q₀.zero, log_zero, zero_div, mul_zero, mul_zero]
  · exact (full.placed (fun i : ↥I => i.val) Y X hX).symm.trans (small.value Y X hX)

end
end Q484.Tensor
