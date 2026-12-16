import Q484.Curve.EllipticCoordinates
import Q484.Curve.EllipticProjective
import Q484.Curve.EllipticParameter

namespace Q484.Curve
open Q484.Geometry WeierstrassCurve WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj
noncomputable section

abbrev descentProjective (K : Type) [Field K] : WeierstrassCurve.Projective K :=
  (descentCurve K).toProjective

theorem descentProjective_natural {K L : Type} [Field K] [CharZero K] [DecidableEq K]
    [Field L] [CharZero L] [DecidableEq L] (φ : K →+* L)
    (P : ellipticTriple (descentProjective K)) (Q : ellipticTriple (descentProjective L))
    (h : Q.val ≈ φ ∘ P.val) :
    descentPointMap φ (tripleToAffine (descentProjective K) P) =
      tripleToAffine (descentProjective L) Q := by
  have hp := (ellipticTriple_iff (descentProjective K) P.val).mpr P.property
  have hq := (ellipticTriple_iff (descentProjective L) Q.val).mpr Q.property
  have hm : (descentProjective L).Nonsingular (φ ∘ P.val) := by
    obtain ⟨u, hu⟩ := h
    rw [← hu] at hq
    exact (nonsingular_smul _ u.isUnit).mp hq
  change descentPointMap φ (Point.toAffine (descentProjective K) P.val) =
    Point.toAffine (descentProjective L) Q.val
  rw [Point.toAffine_of_equiv h]
  by_cases hz : P.val 2 = 0
  · have hz' : (φ ∘ P.val) 2 = 0 := by simp [hz]
    rw [Point.toAffine_of_Z_eq_zero hz, Point.toAffine_of_Z_eq_zero hz', map_zero]
  · have hz' : (φ ∘ P.val) 2 ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr hz
    rw [Point.toAffine_of_Z_ne_zero hp hz, Point.toAffine_of_Z_ne_zero hm hz']
    change Affine.Point.some _ _ (descentNonsingularMap φ ((nonsingular_of_Z_ne_zero hz).mp hp)) = _
    rw [Affine.Point.some.injEq]
    simp only [map_div₀, Function.comp_apply, and_self]

/-- Homogeneous representatives of the cubic. All compatibility conditions
are invariant under independent rescaling of the representatives. -/
structure CubicRepresentatives (E : AbelianVariety ℚ) where
  rep : ∀ (K : Type) [Field K] [CharZero K], E.pointsOver K → ellipticTriple (descentProjective K)
  separate : ∀ (K : Type) [Field K] [CharZero K] (x y : E.pointsOver K),
    (rep K x).val ≈ (rep K y).val → x = y
  exhaust : ∀ (K : Type) [Field K] [CharZero K] (P : ellipticTriple (descentProjective K)),
    ∃ x, (rep K x).val ≈ P.val
  plus : ∀ (K : Type) [Field K] [CharZero K] (x y : E.pointsOver K),
    (rep K (x + y)).val ≈ (descentProjective K).add (rep K x).val (rep K y).val
  base : ∀ {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    (φ : K →+* L) (x : E.pointsOver K),
    (rep L (restrictPoints E.variety (ellipticFieldArrow φ) x)).val ≈ φ ∘ (rep K x).val

namespace CubicRepresentatives
variable {E : AbelianVariety ℚ} (c : CubicRepresentatives E)

def affineEquiv (K : Type) [Field K] [CharZero K] [DecidableEq K] :
    E.pointsOver K ≃+ (descentCurve K).Point where
  toEquiv := Equiv.ofBijective (fun x => tripleToAffine (descentProjective K) (c.rep K x)) (by
    constructor
    · intro x y h
      exact c.separate K x y ((tripleToAffine_eq_iff _ _ _).mp h)
    · intro p
      obtain ⟨P, rfl⟩ := tripleToAffine_surjective (descentProjective K) p
      obtain ⟨x, hx⟩ := c.exhaust K P
      exact ⟨x, (tripleToAffine_eq_iff _ _ _).mpr hx⟩)
  map_add' x y := by
    change Point.toAffine (descentProjective K) (c.rep K (x + y)).val =
      Point.toAffine (descentProjective K) (c.rep K x).val +
        Point.toAffine (descentProjective K) (c.rep K y).val
    rw [Point.toAffine_of_equiv (c.plus K x y)]
    exact Point.toAffine_add ((ellipticTriple_iff _ _).mpr (c.rep K x).property)
      ((ellipticTriple_iff _ _).mpr (c.rep K y).property)

def coordinates : EllipticCoordinates E where
  t := c.affineEquiv
  natural φ x := descentProjective_natural φ (c.rep _ x)
    (c.rep _ (restrictPoints E.variety (ellipticFieldArrow φ) x)) (c.base φ x)

theorem parameter {K : Type} [Field K] [CharZero K] [DecidableEq K] (x : E.pointsOver K) :
    ellipticParameter (c.coordinates.t K x) = -(c.rep K x).val 0 / (c.rep K x).val 1 := by
  let P := c.rep K x
  have hp := (ellipticTriple_iff (descentProjective K) P.val).mpr P.property
  change ellipticParameter (Point.toAffine (descentProjective K) P.val) = -P.val 0 / P.val 1
  by_cases hz : P.val 2 = 0
  · rw [Point.toAffine_of_Z_eq_zero hz, X_eq_zero_of_Z_eq_zero hp.left hz, neg_zero, zero_div]
    rfl
  · rw [Point.toAffine_of_Z_ne_zero hp hz]
    change -(P.val 0 / P.val 2) / (P.val 1 / P.val 2) = _
    rw [← neg_div, div_div_div_cancel_right₀ hz]

end CubicRepresentatives
end
end Q484.Curve
