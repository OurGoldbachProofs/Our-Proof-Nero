import Q484.Height.BernardiSlope
import Q484.Height.BernardiTwoSecants

namespace Q484.Height
open IsLocalRing

/-- Integral smooth points. The two secants account for both summands,
including the case when their reductions coincide at a two-torsion point. -/
theorem bernardi_integral_order {R K : Type*} [CommRing R] [IsLocalRing R] [Field K]
    (W : WeierstrassCurve.Affine R) (j : R →+* K) {x y u w : R}
    (P : W.Equation x y) (Q : W.Equation u w)
    (smooth : (W.map (residue R)).Nonsingular (residue R x) (residue R y))
    (v : AddValuation K (WithTop ℤ)) (ν : AddValuation R (WithTop ℤ))
    (ext : ∀ r, v (j r) = ν r) (nonneg : ∀ r, 0 ≤ ν r)
    (units : ∀ r, IsUnit r → ν r = 0) (hne : j x ≠ j u)
    {m a b : ℤ} (hm : v (j x - j u) = m)
    (ha : min 0 (v ((W.map j).addX (j x) (j u) ((j y-j w)/(j x-j u)))) =
      ((-2*a : ℤ) : WithTop ℤ))
    (hb : min 0 (v ((W.map j).addX (j x) (j u) ((j y-(W.map j).negY (j u) (j w))/(j x-j u)))) =
      ((-2*b : ℤ) : WithTop ℤ)) : m = a + b := by
  have hn (r : R) : 0 ≤ v (j r) := (ext r).symm ▸ nonneg r
  have H := bernardi_slope (W.map j) v (j x) (j u) (j y) (j w) hne
    (hn x) (hn u) (hn W.a₁) (hn W.a₂)
  have J := bernardi_slope (W.map j) v (j x) (j u) (j y) ((W.map j).negY (j u) (j w))
    hne (hn x) (hn u) (hn W.a₁) (hn W.a₂)
  rw [ha,hm] at H
  rw [hb,hm] at J
  have h := bernardiAffine_two_min W P Q smooth ν nonneg units
  simp only [← ext, map_sub, map_add, map_mul, hm] at h
  have e : j y - (W.map j).negY (j u) (j w) = j y + j w + j W.a₁ * j u + j W.a₃ := by
    change j y - (-j w - j W.a₁ * j u - j W.a₃) = _
    ring
  rw [e] at J
  have eq := congrArg₂ (· + ·) H J
  rw [add_add_add_comm (min _ _) (min _ _) (min _ _) (min _ _),h] at eq
  norm_cast at eq
  omega

end Q484.Height
