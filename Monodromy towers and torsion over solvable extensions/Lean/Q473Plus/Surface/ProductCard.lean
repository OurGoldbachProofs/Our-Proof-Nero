import Q473Plus.TowerLog
import Q473Plus.PrimaryTower

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety

theorem product_card {I : Type*} [Fintype I] {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (p : I → ℕ) (inj : Function.Injective p)
    (hp : ∀ i, (p i).Prime)
    (away : ∀ l : ℕ, l.Prime → l ∉ Set.range p → ∀ x : SolTorsion A, l • x = 0 → x = 0)
    (h : ℕ) (d : I → ℕ)
    (count : ∀ i, Nat.card (PrimaryTower A (p i) h) = p i ^ d i) :
    Nat.card (torsionOver A (solvableLayer K h)) = ∏ i, p i ^ d i := by
  classical
  have tor : ∀ x : SolTorsion A, 0 < addOrderOf x := by
    intro x
    obtain ⟨n,hn,he⟩ := x.property.2
    exact Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero
      (show n • x = 0 from Subtype.ext he)) hn
  have supp : ∀ l : ℕ, l.Prime → (∃ y : SolTorsion A, l • y = 0 ∧ y ≠ 0) → ∃ i, p i = l := by
    rintro l hl ⟨x,hx,hne⟩
    exact Classical.byContradiction fun hn => hne (away l hl hn x hx)
  let e := decompose p hp inj tor supp (layers A)
  let t := ((layerEquiv A h).symm.toEquiv.trans (e.restrict h).toEquiv).trans
    (layerProduct (primaryLayers p (layers A)) h)
  letI ft (i : I) : Finite (PrimaryTower A (p i) h) :=
    Nat.finite_of_card_ne_zero (by rw [count i]; exact pow_ne_zero _ (hp i).ne_zero)
  letI fi (i : I) : Fintype (PrimaryTower A (p i) h) := Fintype.ofFinite _
  rw [Nat.card_congr t]
  change Nat.card (∀ i, ↥(PrimaryTower A (p i) h)) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => Nat.card_eq_fintype_card.symm.trans (count i)

end Q473Plus.Surface
