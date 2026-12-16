import Q484.Tensor.PhysicalSystem
import Q484.Spectral.RepeatedChainBound

namespace Q484.HeightGrid
open Q484.Tensor Q484.Spectral Real
open scoped Classical

variable {s d t A ρ : ℕ} {I H : Type} [Fintype I] [Fintype H]
  [DecidableEq I] [DecidableEq H] {G : OrdinarySystem (ChainSites s)}
  {a : ℝ} {cost : ℕ → ℝ}

set_option maxHeartbeats 2400000 in
theorem station_price (P : PhysicalSystem s d t A ρ I H G a cost) (ha : 0 < a)
    (U : (Fin s → Fin 2) → ℕ →
      Matrix (Fin (packingBound A P.r s) × H) (Fin (packingBound A P.r s) × H) ℂ)
    (D : (Fin s → Fin 2) → ℕ →
      Matrix (gaugeRepeatState I H A P.r s) (gaugeRepeatState I H A P.r s) ℂ)
    (R : Matrix (gaugeRepeatState I H A P.r s) (EndIndex s d) ℂ)
    (L : Matrix (EndIndex s d) (gaugeRepeatState I H A P.r s) ℂ)
    (bit : ∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
      U w i.val = U w' i.val ∧ D w i.val = D w' i.val)
    (rank : ∀ w (i : Fin s), (D w i.val).rank ≤ ρ) :
    G.value (siteBasis s d t) (chainOutput (fun w j =>
      Matrix.kronecker (1 : Matrix (Fin P.r × I) (Fin P.r × I) ℂ) (U w j) + D w j) R L) ≤
      exp ((t * ∑ i : Fin (s+1), cost i.val) * log 2 / a) := by
  let b := transferInput s d (Fin P.r × I) (Fin (packingBound A P.r s) × H)
  have aux := repeatedChainBound U D R L bit rank (G.value (siteBasis s d t))
    (P.E.value (extendedBasis s d t)) P.extend
    (P.E.value (fun i => Fin t × (Fin s ⊕ Bool) → b i)) (P.E.value b)
    (P.E.mono _ _) (P.E.mult (Fin t × (Fin s ⊕ Bool)) (fun _ => b))
    (P.E.nonneg _) (P.E.value (fun _ => Unit)) (P.E.mono _ _) (P.E.unit 1 one_ne_zero)
    P.τ P.place cost a (t * ∑ i : Fin (s+1), cost i.val) 0 ha P.step
    (by simp) (P.last _ R L)
  simpa only [mul_zero, zero_div, sub_zero] using aux

end Q484.HeightGrid
