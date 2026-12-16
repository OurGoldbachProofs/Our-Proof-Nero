import Q473Plus.SmithCard

namespace Q473Plus
open Module Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact

variable {p m : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem primary_index (A : AbelianVariety K) (E : LayerCoordinates p (Fin m) A.Points)
    (h : ℕ) [Finite (PrimaryTower A p h)] :
    Nat.card (PrimaryTower A p h) =
    (integralCoinvariants (LayerCoordinates.representation (Gal K) E).range h).toAddSubgroup.index := by
  obtain ⟨b,e,_,hs,⟨iso⟩⟩ := primaryOrderedFactors A E h
  have sur : Function.Surjective (smithReduction b e) := by
    intro y
    refine ⟨b.equivFun.symm (fun i => ((y i).val : ℤ_[p])),?_⟩
    funext i
    change PadicInt.toZModPow (e i) (b.equivFun (b.equivFun.symm (fun j => ((y j).val : ℤ_[p]))) i) = y i
    rw [LinearEquiv.apply_symm_apply]
    simp
  rw [hs,← smith_kernel, Nat.card_congr iso.toEquiv]
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ sur).toEquiv).symm

theorem field_index (A : AbelianVariety K)
    (away : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion A, l • x = 0 → x = 0)
    (E : LayerCoordinates p (Fin m) A.Points) (h : ℕ) [Finite (PrimaryTower A p h)] :
    Nat.card (torsionOver A (solvableLayer K h)) =
    (integralCoinvariants (LayerCoordinates.representation (Gal K) E).range h).toAddSubgroup.index :=
  (Nat.card_congr (singlePrimeLayer A p away h).symm.toEquiv).trans (primary_index A E h)

end Q473Plus

