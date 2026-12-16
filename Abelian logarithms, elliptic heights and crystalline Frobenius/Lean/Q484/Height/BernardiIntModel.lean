import Q484.Height.BernardiModel
import Q484.Height.BernardiValRing

namespace Q484.Height
open IsLocalRing

local instance bernardiIntPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {G : Type*} [AddCommGroup G]
    (W : WeierstrassCurve.Affine ℤ) (x y : G → ℚ)

/-- Nonsingular reduction of the integral points on the given equation. -/
abbrev BernardiIntSmooth : Prop :=
  ∀ p : Nat.Primes, ∀ A, A ≠ 0 → 0 ≤ bernardiVal p.val (x A) →
    ∃ a b : bernardiValRing p.val,
      bernardiValIncl p.val a = x A ∧ bernardiValIncl p.val b = y A ∧
        ((W.map (Int.castRingHom (bernardiValRing p.val))).map
          (residue (bernardiValRing p.val))).Nonsingular
          (residue (bernardiValRing p.val) a) (residue (bernardiValRing p.val) b)

/-- The local rings and all coefficient maps are determined by the
integral equation, including at places of bad reduction. -/
noncomputable def bernardiIntModel (smooth : BernardiIntSmooth W x y) :
    BernardiModel (W.map (Int.castRingHom ℚ)) x y where
  R p := bernardiValRing p.val
  ring _ := inferInstance
  localRing p := bernardiValRing_local p.val
  model p := W.map (Int.castRingHom (bernardiValRing p.val))
  j p := bernardiValIncl p.val
  baseChange p := by
    have h : (bernardiValIncl p.val).comp (Int.castRingHom (bernardiValRing p.val)) =
        Int.castRingHom ℚ := Subsingleton.elim _ _
    exact congrArg (fun f : ℤ →+* ℚ => W.map f) h
  nonneg p := bernardiValRing_nonneg p.val
  units p := bernardiValRing_units p.val
  smooth := smooth

end Q484.Height