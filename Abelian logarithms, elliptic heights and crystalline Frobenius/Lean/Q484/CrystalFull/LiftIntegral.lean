import Q484.CrystalFull.LiftOpen
import Q484.CrystalFull.LiftValue

namespace Q484.CrystalFull
open Filter Q484.Crystal MvPolynomial

/-- A denominator nonzero on the special fibre is a unit, so the
generic output belongs to the integral affine chart. -/
theorem integral_fraction {R K k : Type*} [CommRing R] [Field K] [Field k]
    (f : R →+* K) (red : R →+* k) (locality : ∀ t, red t ≠ 0 → IsUnit t)
    (P Q : MvPolynomial Bool R) (x : Bool → R)
    (nz : eval (red ∘ x) (MvPolynomial.map red Q) ≠ 0) :
    ∃ y : R, eval (f ∘ x) (MvPolynomial.map f P) /
      eval (f ∘ x) (MvPolynomial.map f Q) = f y := by

  rw [lift_eval_map] at nz
  rw [lift_eval_map,lift_eval_map]
  obtain ⟨u,hu⟩ := locality _ nz
  refine ⟨eval x P * ↑(u⁻¹),?_⟩
  rw [map_mul,← hu,div_eq_mul_inv]
  have h : f ↑u * f ↑(u⁻¹) = 1 := by rw [← map_mul,Units.mul_inv,map_one]
  rw [inv_eq_of_mul_eq_one_right h]

/-- An affine reduction chart in the two directions needed for the proof.
The inputs to these implications involve the point only, not a prescribed map. -/
def affineReduction {R K k : Type*} [CommRing R] [Field K] [Field k]
    (f : R →+* K) (red : R →+* k)
    (E : WeierstrassCurve.Affine K) (D : WeierstrassCurve.Affine k)
    (r : E.Point → D.Point) : Prop :=
  (∀ z, r z ∈ affineOpen D → ∃ x : Bool → R,
    affineCoords E z = f ∘ x ∧ affineCoords D (r z) = red ∘ x) ∧
  ∀ z ∈ affineOpen E, ∀ y : Bool → R, affineCoords E z = f ∘ y →
    r z ∈ affineOpen D ∧ affineCoords D (r z) = red ∘ y

end Q484.CrystalFull

