import Q484.Crystal.PDNilpotent

namespace Q484.Crystal
open KaehlerDifferential
noncomputable section
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (d : Derivation R A A) (x : A) (hx : d x = 1)
    (gen : ∀ w : Ω[A⁄R], ∃ c : A, c • D R A x = w)

include hx gen in
theorem pdCoeff_bijective : Function.Bijective d.liftKaehlerDifferential := by
  have h (c : A) : d.liftKaehlerDifferential (c • D R A x) = c := by
    rw [map_smul,d.liftKaehlerDifferential_comp_D,hx,smul_eq_mul,mul_one]
  constructor
  · intro w v he
    obtain ⟨a,rfl⟩ := gen w
    obtain ⟨b,rfl⟩ := gen v
    rw [h,h] at he
    rw [he]
  · exact fun c => ⟨c • D R A x,h c⟩

def pdCoordinateOfDerivation (p : ℕ) (hp : p.Prime) (a : ℕ) (ha : (p : A) ^ a = 0) :
    PDCoordinate R A where
  coeff := LinearEquiv.ofBijective _ (pdCoeff_bijective d x hx gen)
  nilpotent y := by
    refine ⟨p*a,?_⟩
    have he : (d.liftKaehlerDifferential.restrictScalars R).comp
        (D R A).toLinearMap = d.toLinearMap :=
      LinearMap.ext fun t => d.liftKaehlerDifferential_comp_D t
    change (((d.liftKaehlerDifferential.restrictScalars R).comp
      (D R A).toLinearMap) ^ (p*a)) y = 0
    rw [he,pdDeriv_nilpotent p hp a ha d x hx gen,LinearMap.zero_apply]

theorem pdCoordinateOfDerivation_apply (p : ℕ) (hp : p.Prime) (a : ℕ)
    (ha : (p : A) ^ a = 0) (y : A) :
    (pdCoordinateOfDerivation d x hx gen p hp a ha).deriv y = d y :=
  d.liftKaehlerDifferential_comp_D y

end
end Q484.Crystal
