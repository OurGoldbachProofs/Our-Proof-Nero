import Q484.Curve.SigmaPolarSplit
import Q484.Curve.SigmaFiniteBijective
import Q484.Curve.DifferentialInverse

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj

theorem sigma_split_actual {F : Type} [Field F] [IsAlgClosed F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra F L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i], IsClosedImmersion i.left →
      ∃ (Y : AbelianVariety F) (φ : P.variety ⟶ Y.variety),
        IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (X Y : AbelianVariety F) (u : X.variety ⟶ Y.variety) [IsMonHom u]
    (sur : Function.Surjective (mapPoints X Y u)) :
    ∃ (s : Y.variety ⟶ X.variety) (_ : IsMonHom s) (t : ℕ), 0 < t ∧
      s ≫ u = Y.multiplication (t : ℤ) := by
  obtain ⟨Z,j,mj,onto,fin⟩ := sigma_polar_complement ff polar X Y u sur
  obtain ⟨s,ms,t,ht,eq⟩ := differential_inverse Z Y (j ≫ u)
    (sigma_finite_bijective L p Z Y (j ≫ u) onto fin)
  exact ⟨s ≫ j,inferInstance,t,ht,(Category.assoc s j u).trans eq⟩

end Q484.Curve
