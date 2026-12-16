import Q484.TraceNext.Origin
import Q484.Smooth.JointSampling

namespace Q484.TraceNext
open Q484.Smooth Q484.Corners

variable {α β C G Ξ : Type} {d k N J : ℕ} [NeZero N]
local notation "Rows" => ((α × β → JetIndex d J) × (Fin k → Fin N))
local notation "Slots" => (α × β × Fin d)

/-- Common individual register boxes give a common partition of the product.
Reindexing the product does not impose any alignment with the residue cubes. -/
theorem jointJetCells [Fintype α] [Fintype β] (e : Fin k ≃ Slots)
    (q : α × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (box : α × β → JetIndex d J × G → C) (B : ℕ)
    (M : Ξ → α × β → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (hdiam : ∀ r x y, box r x = box r y → ∀ i : Fin d,
      (((q r x.2 i).val : ℤ) + (N : ℤ) * (x.1.val i : ℤ) -
        (((q r y.2 i).val : ℤ) + (N : ℤ) * (y.1.val i : ℤ))).natAbs ≤ B)
    (hsupp : ∀ l r x y, M l r x y ≠ 0 → box r x = box r y) :
    let cell := fun p : Rows => fun r => box r (jetBoxEquiv q hq e J p r)
    let mat := fun l => (jointMatrix (M l)).submatrix (jetBoxEquiv q hq e J) (jetBoxEquiv q hq e J)
    (∀ p p', cell p = cell p' → ∀ j,
      (jetFrequency e p j - jetFrequency e p' j).natAbs ≤ B) ∧
    (∀ l i j, mat l i j ≠ 0 → cell i = cell j) := by
  intro cell mat
  have he (p : Rows) (j : Slots) :
      jetFrequency e p j = fullJetLift q (jetBoxEquiv q hq e J p) j := by
    simpa only [jetFrequency, Equiv.apply_symm_apply] using
      (jetBox_lift q hq e p (e.symm j)).symm
  constructor
  · intro p p' hp j
    rw [he p j, he p' j]
    exact hdiam (j.1,j.2.1) _ _ (congrFun hp (j.1,j.2.1)) j.2.2
  · intro l i j h
    funext r
    apply hsupp l r (jetBoxEquiv q hq e J i r) (jetBoxEquiv q hq e J j r)
    intro hz
    apply h
    change (∏ a, M l a (jetBoxEquiv q hq e J i a) (jetBoxEquiv q hq e J j a)) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ r) hz

end Q484.TraceNext
