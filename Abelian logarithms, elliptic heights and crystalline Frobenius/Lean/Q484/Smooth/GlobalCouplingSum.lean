import Q484.Smooth.GridCoefficient
import Q484.Upper.CouplingChart

namespace Q484.Smooth
open Q484.Upper
variable {σ Λ W κ : Type} [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
    [Fintype κ] [DecidableEq κ] {n k N : ℕ} [NeZero N]

theorem globalCoupling_sum (full : Finset σ) (key : Fin n ↪ (Fin k → κ))
    (v : ↥full → Λ → Fin n → ZMod N) (H : ↥full → Fin n → ℂ)
    (rest : W → (Fin k → κ) → (↥full → Λ) → ℂ × (σ → ℂ))
    (b : W → Fin k → κ → ℂ) (p : Fin n) (s : Finset (Fin k))
    (l : ↥full → Λ) (w : W) (i : Fin k → Fin N)
    (z : Fin k → κ → ℂ)
    (hz : ∀ j u, (if u = key p j then ((i j).val : ℂ) else 0) + b w j u = z j u)
    (c : (Fin k → κ) → ℂ × (σ → ℂ))
    (hc : ∀ a, gridCoefficient full key v H rest w a l = c a) :
    couplingPhase Finset.univ (coordinatePhase (gridCoefficient full key v H rest) b (key p))
      s (l,w,i) =
      (-1 : ℂ)^(k-s.card) • ∑ a, (∏ j, z j (a j)) • c a := by
  unfold couplingPhase signedPhase
  simp only [coordinatePhase_sum, Fintype.card_fin, Int.cast_natCast, Pi.smul_apply,
    Finset.sum_apply, hz, hc]

end Q484.Smooth
