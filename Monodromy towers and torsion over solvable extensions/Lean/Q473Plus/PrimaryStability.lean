import Q473Plus.Stabilize
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety
variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  [∀ h, Finite (torsionOver A (solvableLayer K h))]


theorem stable_iff_primary_finite (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (support : ∀ p : ℕ, p.Prime → p ∉ S → ∀ x : SolTorsion A, p • x = 0 → x = 0) :
    (∃ n, ∀ k ≥ n, layers A k = layers A n) ↔
      ∀ p ∈ S, Finite (primaryPart (SolTorsion A) p) := by
  classical
  letI : ∀ h, Finite (layers A h) := fun h =>
    Finite.of_injective (layerEquiv A h) (layerEquiv A h).injective
  rw [stabilizes_iff_finite (layers A) (layers_mono A) (exhausts A)]
  constructor
  · intro h p _
    exact Finite.of_injective (primaryPart (SolTorsion A) p).subtype Subtype.val_injective
  · intro h
    let val : ↥S → ℕ := Subtype.val
    letI : ∀ i : ↥S, Finite (primaryPart (SolTorsion A) (val i)) := fun i => h i i.property
    have tor : ∀ x : SolTorsion A, 0 < addOrderOf x := by
      intro x
      obtain ⟨n, hn, he⟩ := x.property.2
      exact Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero
        (show n • x = 0 from Subtype.ext he)) hn
    have supp : ∀ p : ℕ, p.Prime → (∃ y : SolTorsion A, p • y = 0 ∧ y ≠ 0) → ∃ i, val i = p := by
      rintro p h ⟨x,hx,hne⟩
      exact ⟨⟨p,Classical.byContradiction fun hn => hne (support p h hn x hx)⟩,rfl⟩
    let e := decompose val (fun p => hp p p.property) Subtype.val_injective tor supp (layers A)
    exact Finite.of_injective e.equiv e.equiv.injective

end Q473Plus
