import Q484.Signed.WeierstrassDivision
import Q484.Curve.EllipticProjective

namespace Q484.Signed
open Q484.Geometry Q484.Curve WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj

/-- It suffices to have homogeneous representatives covering the cubic
and respecting addition up to projective scaling. -/
theorem weierstrass_divide_projective {K L : Type} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] [DecidableEq L] (E : WeierstrassCurve.Affine K)
    [(E.baseChange L).IsElliptic] (A : AbelianVariety K)
    (rep : A.pointsOver L → ellipticTriple (E.baseChange L).toProjective)
    (exhaust : ∀ P, ∃ x, (rep x).val ≈ (P : ellipticTriple (E.baseChange L).toProjective).val)
    (plus : ∀ x y, (rep (x + y)).val ≈
      (E.baseChange L).toProjective.add (rep x).val (rep y).val)
    (milne : A.MilneFiniteFlat) (p : ℕ) [Fact p.Prime] (n : ℕ)
    (z : WeierstrassCurve.Affine.Point (E.baseChange L)) :
    ∃ y, p ^ n • y = z := by
  let W := (E.baseChange L).toProjective
  let f : A.pointsOver L → W.toAffine.Point := fun x => tripleToAffine W (rep x)
  have hadd (x y : A.pointsOver L) : f (x + y) = f x + f y := by
    change Point.toAffine W (rep (x + y)).val =
      Point.toAffine W (rep x).val + Point.toAffine W (rep y).val
    rw [Point.toAffine_of_equiv (plus x y)]
    exact Point.toAffine_add ((ellipticTriple_iff _ _).mpr (rep x).property)
      ((ellipticTriple_iff _ _).mpr (rep y).property)
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨P,rfl⟩ := tripleToAffine_surjective W q
    obtain ⟨x,hx⟩ := exhaust P
    exact ⟨x, (tripleToAffine_eq_iff _ _ _).mpr hx⟩
  let t : A.pointsOver L →+ W.toAffine.Point :=
    { toFun := f
      map_add' := hadd
      map_zero' := by
        have h := hadd 0 0
        rw [zero_add] at h
        exact add_left_cancel ((add_zero (f 0)).trans h).symm }
  exact weierstrass_divide_over E A t hf milne p n z

end Q484.Signed
