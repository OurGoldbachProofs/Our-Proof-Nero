import Mathlib

namespace Q484.Crystal
open MvPolynomial

variable {R S F : Type*} [CommRing R] [CommRing S] [Field F]

/-- The affine Weierstrass equation at (a/b,c/d), multiplied by b³d².
The two variables of the source plane are indexed by false and true. -/
noncomputable def planeCleared (W : WeierstrassCurve R) (a b c d : MvPolynomial Bool R) :
    MvPolynomial Bool R :=
  c^2*b^3 + C W.a₁*a*c*b^2*d + C W.a₃*c*b^3*d -
    (a^3*d^2 + C W.a₂*a^2*b*d^2 + C W.a₄*a*b^2*d^2 + C W.a₆*b^3*d^2)

noncomputable def planeEquation (W : WeierstrassCurve R) : MvPolynomial Bool R :=
  planeCleared W (X false) 1 (X true) 1

theorem planeCleared_map (f : R →+* S) (W : WeierstrassCurve R)
    (a b c d : MvPolynomial Bool R) :
    MvPolynomial.map f (planeCleared W a b c d) =
      planeCleared (W.map f) (MvPolynomial.map f a) (MvPolynomial.map f b)
        (MvPolynomial.map f c) (MvPolynomial.map f d) := by
  simp [planeCleared, WeierstrassCurve.map]

theorem planeEquation_map (f : R →+* S) (W : WeierstrassCurve R) :
    MvPolynomial.map f (planeEquation W) = planeEquation (W.map f) := by
  simp [planeEquation, planeCleared_map]

/-- The quotient witness specializes even when one denominator collapses. -/
theorem plane_specialize (f : R →+* S) (W T : WeierstrassCurve R)
    (a b c d : MvPolynomial Bool R)
    (h : planeEquation W ∣ planeCleared T a b c d) :
    planeEquation (W.map f) ∣ planeCleared (T.map f)
      (MvPolynomial.map f a) (MvPolynomial.map f b)
      (MvPolynomial.map f c) (MvPolynomial.map f d) := by
  obtain ⟨q,hq⟩ := h
  refine ⟨MvPolynomial.map f q, ?_⟩
  rw [← planeCleared_map, hq, map_mul, planeEquation_map]

theorem plane_specialize_point (f : R →+* F) (W T : WeierstrassCurve R)
    (a b c d : MvPolynomial Bool R)
    (h : planeEquation W ∣ planeCleared T a b c d)
    (p : Bool → F) (hp : (W.map f).toAffine.Equation (p false) (p true))
    (hb : eval p (MvPolynomial.map f b) ≠ 0)
    (hd : eval p (MvPolynomial.map f d) ≠ 0) :
    (T.map f).toAffine.Equation
      (eval p (MvPolynomial.map f a) / eval p (MvPolynomial.map f b))
      (eval p (MvPolynomial.map f c) / eval p (MvPolynomial.map f d)) := by
  rw [WeierstrassCurve.Affine.equation_iff] at hp ⊢
  have hz : eval p (planeEquation (W.map f)) = 0 := by
    simp only [planeEquation, planeCleared, map_sub, map_add, map_mul, map_pow,
      map_one, eval_C, eval_X, one_pow, mul_one]
    exact sub_eq_zero.mpr hp
  obtain ⟨q,hq⟩ := plane_specialize f W T a b c d h
  have he := congrArg (eval p) hq
  rw [map_mul, hz, zero_mul] at he
  simp only [planeCleared, map_sub, map_mul, map_add, map_pow, eval_C] at he
  field_simp
  linear_combination he

end Q484.Crystal
