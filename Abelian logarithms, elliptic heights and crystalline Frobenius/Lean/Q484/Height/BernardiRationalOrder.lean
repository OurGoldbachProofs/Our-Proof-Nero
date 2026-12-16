import Q484.Height.BernardiAllOrders
import Q484.Height.BernardiResidue
import Q484.Height.BernardiDenom

namespace Q484.Height
open IsLocalRing WeierstrassCurve

/-- The local denominator identity in the smooth locus. The input chart
is needed only when the two x-coordinates are integral. -/
theorem bernardi_rational_order (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [IsLocalRing R] (W : WeierstrassCurve.Affine R) (j : R →+* ℚ)
    (nonneg : ∀ r, 0 ≤ bernardiVal p (j r))
    (units : ∀ r, IsUnit r → bernardiVal p (j r) = 0)
    {x y u w : ℚ} (P : (W.map j).Equation x y) (Q : (W.map j).Equation u w)
    (hne : x ≠ u)
    (chart : 0 ≤ bernardiVal p x → 0 ≤ bernardiVal p u →
      ∃ a b c : R, j a = x ∧ j c = u ∧
      (W.map (residue R)).Nonsingular (residue R a) (residue R b))
    {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : x.den = c^2) (hu : u.den = d^2)
    (hp : ((W.map j).addX x u ((W.map j).slope x u y w)).den = a^2)
    (hm : ((W.map j).addX x u ((W.map j).slope x u y ((W.map j).negY u w))).den = b^2) :
    padicValRat p (x-u) = padicValRat p (a : ℚ) + padicValRat p (b : ℚ) -
      (2*padicValRat p (c : ℚ) + 2*padicValRat p (d : ℚ)) := by
  refine bernardi_all_orders (W.map j) (bernardiVal p) P Q hne ?_ ?_ ?_ ?_
    (bernardi_residue W j _ units x u chart)
    (bernardiVal_eq p _ (sub_ne_zero.mpr hne))
    (bernardi_denom p x c hc hx) (bernardi_denom p u d hd hu)
    (bernardi_denom p _ a ha hp) (bernardi_denom p _ b hb hm)
  · simpa [WeierstrassCurve.b₂,Affine.map,map_ofNat] using nonneg W.b₂
  · simpa [WeierstrassCurve.b₄,Affine.map,map_ofNat] using nonneg W.b₄
  · simpa [WeierstrassCurve.b₆,Affine.map,map_ofNat] using nonneg W.b₆
  · simpa [WeierstrassCurve.b₈,Affine.map,map_ofNat] using nonneg W.b₈

end Q484.Height
