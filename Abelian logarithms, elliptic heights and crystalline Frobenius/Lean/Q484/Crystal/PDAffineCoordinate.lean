import Q484.Crystal.PDLocDeriv
import Q484.Crystal.PDFromDerivation

namespace Q484.Crystal
section
variable {R : Type*} [CommRing R] (V : WeierstrassCurve.Affine R)
    (A : Type*) [CommRing A] [Algebra R A] [Algebra V.CoordinateRing A]
    [IsScalarTower R V.CoordinateRing A]

theorem pdAffineCoordinate_x [IsLocalization.Away (pdFy V) A]
    (p : ℕ) (hp : p.Prime) (a : ℕ) (ha : (p : A)^a = 0) :
    ∃ P : PDCoordinate R A, P.deriv (pdLocX V A) = 1 := by
  have h := IsLocalization.map_units A
    (⟨pdFy V,1,pow_one _⟩ : Submonoid.powers (pdFy V))
  obtain ⟨d,hd⟩ := pdLocDeriv_x V A (Submonoid.powers (pdFy V)) h
  refine ⟨pdCoordinateOfDerivation d _ hd (pdAwayGen_x V A) p hp a ha,?_⟩
  rw [pdCoordinateOfDerivation_apply,hd]

theorem pdAffineCoordinate_y [IsLocalization.Away (pdFx V) A]
    (p : ℕ) (hp : p.Prime) (a : ℕ) (ha : (p : A)^a = 0) :
    ∃ P : PDCoordinate R A, P.deriv (pdLocY V A) = 1 := by
  have h := IsLocalization.map_units A
    (⟨pdFx V,1,pow_one _⟩ : Submonoid.powers (pdFx V))
  obtain ⟨d,hd⟩ := pdLocDeriv_y V A (Submonoid.powers (pdFx V)) h
  refine ⟨pdCoordinateOfDerivation d _ hd (pdAwayGen_y V A) p hp a ha,?_⟩
  rw [pdCoordinateOfDerivation_apply,hd]

end

theorem pdAffinePrimitive {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (P : PDCoordinate R A) (w : KaehlerDifferential R A) :
    ∃! t : pdNormalized P.deriv, P.forms t = w :=
  ⟨P.forms.symm w, P.forms.apply_symm_apply w, fun t ht =>
    P.forms.injective (ht.trans (P.forms.apply_symm_apply w).symm)⟩

end Q484.Crystal
