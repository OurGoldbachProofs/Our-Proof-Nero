import Q473Plus.AwaySupport
import Q473Plus.Exact.QuotientTower

namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    {p : ℕ} [Fact p.Prime] {N : Type*} [Fintype N] [DecidableEq N]

theorem single_layer_order
    (away : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion A, l • x = 0 → x = 0)
    (E : LayerCoordinates p N A.Points)
    (h : ℕ) [Finite (PrimaryTower A p h)]
    (b : Module.Basis N ℤ_[p] (N → ℤ_[p])) (e : N → ℕ)
    (hs : integralCoinvariants (LayerCoordinates.representation (Gal K) E).range h =
      Submodule.span ℤ_[p] (Set.range fun i => (p : ℤ_[p]) ^ e i • b i)) :
    Nat.card (torsionOver A (solvableLayer K h)) = p ^ (∑ i, e i) := by
  classical
  let iso := (singlePrimeLayer A p away h).symm.trans (primaryInvariantFactors A E h b e hs)
  rw [Nat.card_congr iso.toEquiv, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [ZMod.card, Finset.prod_pow_eq_pow_sum]

end Q473Plus
