import Q484.Tensor.ProbeGather
import Q484.Spectral.SystemIncidence
import Q484.Spectral.SystemZero
import Q484.Spectral.Nonnegative

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical

variable {S J X : Type} [Fintype S] [Fintype J] [PseudoMetricSpace X]

theorem probeCollapsedCost (p : J → X) (o : X) (h : ∀ j, p j = o)
    (Y : J → Type) [∀ i, Fintype (Y i)] (cost : ℝ) (hn : 0 ≤ cost)
    (gather : cost ≤ ∑ i, dist (p i) o * Real.logb 2 (Fintype.card (Y i))) :
    cost = 0 := by
  exact le_antisymm (by simpa [h] using gather) hn

theorem probeCollapsedPlaced (Q : OrdinarySystem S) (f : J → S) (a : ℝ) (ha : 0 ≤ a)
    (p : J → X) (o : X) (h : ∀ i, p i = o)
    (Y : J → Type) [∀ i, Fintype (Y i)] (V : (∀ i, Y i) → ℂ)
    (gather : V ≠ 0 → a * (log (Q.placed f Y V) / log 2) ≤
      ∑ i, dist (p i) o * Real.logb 2 (Fintype.card (Y i))) :
    a * (log (Q.placed f Y V) / log 2) = 0 := by
  by_cases hv : V = 0
  · subst V
    have hz : incidenceTensor f Y 0 = 0 := rfl
    rw [OrdinarySystem.placed, hz, Q.zero, Real.log_zero, zero_div, mul_zero]
  have hn : incidenceTensor f Y V ≠ 0 := by
    intro he
    apply hv
    funext x
    have hx := congrFun he (incidenceEquiv f Y x)
    simpa [incidenceTensor] using hx
  have h1 : 1 ≤ Q.placed f Y V :=
    ordinary_one_le _ hn (Q.value (incidenceBasis f Y)) (Q.value (fun _ => Unit))
      (Q.mono _ _) Q.unit
  exact probeCollapsedCost p o h Y _ (mul_nonneg ha
    (div_nonneg (Real.log_nonneg h1) (Real.log_nonneg (by norm_num)))) (gather hv)

variable (I : Set S) [Fintype ↥I] (Q : OrdinarySystem S) (Q₀ : OrdinarySystem ↥I)
    (a : ℝ) (p : S → X) (o : X) (h : ∀ i : ↥I, p i.val = o)

include h in
theorem probeCollapsedSupportScaled (ha : 0 ≤ a)
    (gather : ∀ (Y : ↥I → Type) [∀ i, Fintype (Y i)] (V : (∀ i, Y i) → ℂ), V ≠ 0 →
      a * (log (Q.placed Subtype.val Y V) / log 2) ≤
        ∑ i : ↥I, dist (p i.val) o * Real.logb 2 (Fintype.card (Y i)))
    (Y : ↥I → Type) [∀ i, Fintype (Y i)] (V : (∀ i, Y i) → ℂ) :
    a * (log (Q.placed Subtype.val Y V) / log 2) =
      0 * (log (Q₀.value Y V) / log 2) := by
  rw [zero_mul]
  exact probeCollapsedPlaced Q Subtype.val a ha (fun i : ↥I => p i.val) o h Y V (gather Y V)

include h in
theorem probeCollapsedSupport
    (gather : ∀ (Y : ↥I → Type) [∀ i, Fintype (Y i)] (V : (∀ i, Y i) → ℂ), V ≠ 0 →
      log (Q.placed Subtype.val Y V) / log 2 ≤
        ∑ i : ↥I, dist (p i.val) o * Real.logb 2 (Fintype.card (Y i)))
    (Y : ↥I → Type) [∀ i, Fintype (Y i)] (V : (∀ i, Y i) → ℂ) :
    a * (log (Q.placed Subtype.val Y V) / log 2) =
      0 * (log (Q₀.value Y V) / log 2) := by
  have hz := probeCollapsedPlaced Q Subtype.val 1 zero_le_one
    (fun i : ↥I => p i.val) o h Y V (by simpa only [one_mul] using gather Y V)
  rw [one_mul] at hz
  rw [hz, mul_zero, zero_mul]

end Q484.Tensor
