import Q484.Height.CofiniteCast

namespace Q484.Height
open WeierstrassCurve

local instance bernardiBadPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem bernardi_bad (W : WeierstrassCurve.Affine ℤ) (h : W.Δ ≠ 0) :
    ∃ bad : Finset Nat.Primes, ∀ p : Nat.Primes, p ∉ bad →
      (W.map (Int.castRingHom (ZMod p.val))).IsElliptic := by
  classical
  have fin : {p : Nat.Primes | (W.Δ : ZMod p.val) = 0}.Finite := by
    have hc : {p : Nat.Primes | (W.Δ : ZMod p.val) ≠ 0}ᶜ.Finite := cofinite_cast W.Δ h
    simpa only [Set.compl_setOf, not_not] using hc
  refine ⟨fin.toFinset, fun p hp => ?_⟩
  constructor
  simp only [Affine.map, map_Δ, Int.coe_castRingHom, isUnit_iff_ne_zero]
  exact fun hz => hp (fin.mem_toFinset.mpr hz)

end Q484.Height
