import Mathlib.AlgebraicGeometry.ValuativeCriterion

open CategoryTheory AlgebraicGeometry

namespace Q484.Geometry

universe u

/-- Extend the generic point over a valuation subring containing the
image of the base field. The base map is supplied explicitly. -/
theorem properLift {K L : Type u} [Field K] [Field L]
    (A : Over (Spec (.of K))) [IsProper A.hom]
    (R : ValuationSubring L) (b : K →+* R) (x : Spec (.of L) ⟶ A.left)
    (hx : x ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫
      Spec.map (CommRingCat.ofHom b)) :
    ∃ y : Spec (.of R) ⟶ A.left,
      Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ y = x ∧
      y ≫ A.hom = Spec.map (CommRingCat.ofHom b) := by
  let sq : ValuativeCommSq A.hom :=
    { R := R
      K := L
      i₁ := x
      i₂ := Spec.map (CommRingCat.ofHom b)
      commSq := ⟨hx⟩ }
  have h : ValuativeCriterion A.hom := by
    have hp : IsProper A.hom := inferInstance
    rw [IsProper.eq_valuativeCriterion] at hp
    exact hp.1.1.1
  obtain ⟨u⟩ := h sq
  exact ⟨u.default.l, u.default.fac_left, u.default.fac_right⟩

end Q484.Geometry
