import Q473Plus.TowerLog
namespace Q473Plus
open Filter Q473.Main Q473.Fields Q473.Variety
variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

theorem total_log_law (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (support : ∀ p : ℕ, p.Prime → p ∉ S → ∀ x : SolTorsion A, p • x = 0 → x = 0)
    [∀ h, Finite (torsionOver A (solvableLayer K h))]
    (law : ∀ p ∈ S, LogLaw (fun h => Real.log (Nat.card (PrimaryTower A p h)))) :
    LogLaw (fun h => Real.log (Nat.card (torsionOver A (solvableLayer K h)))) := by
  classical
  let val : ↥S → ℕ := Subtype.val
  have tor : ∀ x : SolTorsion A, 0 < addOrderOf x := by
    intro x
    obtain ⟨n, hn, he⟩ := x.property.2
    exact Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero
      (show n • x = 0 from Subtype.ext he)) hn
  have supp : ∀ p : ℕ, p.Prime → (∃ y : SolTorsion A, p • y = 0 ∧ y ≠ 0) → ∃ i, val i = p := by
    rintro p h ⟨x,hx,hne⟩
    exact ⟨⟨p,Classical.byContradiction fun hn => hne (support p h hn x hx)⟩,rfl⟩
  let e := decompose val (fun p => hp p p.property) Subtype.val_injective tor supp (layers A)
  apply logLaw_congr (sum_log_law (fun p : ↥S => fun h => Real.log (Nat.card (PrimaryTower A p.val h)))
    (fun p => law p p.property))
  apply Eventually.of_forall
  intro h
  letI : ∀ p : ↥S, Finite (PrimaryTower A p.val h) := fun p => primaryFinite A p.val h
  let t := ((layerEquiv A h).symm.toEquiv.trans (e.restrict h).toEquiv).trans
    (layerProduct (primaryLayers val (layers A)) h)
  rw [Nat.card_congr t]
  exact log_card_pi (fun p : ↥S => ↥(PrimaryTower A p.val h))

end Q473Plus
