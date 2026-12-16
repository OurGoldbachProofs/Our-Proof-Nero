import Mathlib

open MvPolynomial
namespace Q484.Projection.ProjectiveChart
variable {ι K R : Type} [Field K] [CommRing R]

theorem scale_homogeneous (f g : MvPolynomial ι K →+* R) (c : R)
    (hc : ∀ a, f (C a) = g (C a)) (hx : ∀ j, f (X j) = g (X j) * c)
    {n : ℕ} {p : MvPolynomial ι K} (hp : IsWeightedHomogeneous 1 p n) :
    f p = g p * c ^ n := by
  classical
  have aux (d : ι →₀ ℕ) (r : K) :
      f (monomial d r) = g (monomial d r) * c ^ d.degree := by
    induction d using Finsupp.induction with
    | zero => simpa using hc r
    | single_add a b d _ _ ih =>
      rw [map_add, Finsupp.degree_single, pow_add]
      simp only [monomial_single_add, map_mul, map_pow, hx, ih]
      ring
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_mul]
  | monomial d r hr =>
    rw [aux, Finsupp.degree_eq_weight_one, ← Pi.one_def, hr]

end Q484.Projection.ProjectiveChart
