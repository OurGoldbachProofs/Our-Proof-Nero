import Q473Plus.CoinvariantOrder

namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact

variable {p m : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    {V : Type*} [AddCommGroup V]

theorem field_relative_order (A : AbelianVariety K)
    (away : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion A, l • x = 0 → x = 0)
    (E : LayerCoordinates p (Fin m) A.Points) (h : ℕ) [Finite (PrimaryTower A p h)]
    (f : (Fin m → ℤ_[p]) →+ V) (L D : AddSubgroup V) (range : f.range = L)
    (eq : ∀ x, x ∈ integralCoinvariants (LayerCoordinates.representation (Gal K) E).range h ↔
      f x ∈ D) :
    Nat.card (torsionOver A (solvableLayer K h)) = D.relIndex L := by
  have he : (integralCoinvariants (LayerCoordinates.representation (Gal K) E).range h).toAddSubgroup =
      D.comap f := AddSubgroup.ext eq
  rw [field_index A away E h,he,AddSubgroup.index_comap,range]

end Q473Plus
