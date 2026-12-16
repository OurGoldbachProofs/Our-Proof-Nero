import Q473Plus.Volume.Cartier

namespace Q473Plus.Volume.Cartier

/-- On a pairwise overlap x = u y, source coefficients have transition
l and the ample coefficients have transition a. The auxiliary section
has transition a u^j / l. Cancellation occurs in the ambient overlap
before passage to the possibly nonreduced quotient. -/
theorem restriction_overlap {A R S T : Type} [AddCommGroup A] [Module ℂ A]
    [CommRing R] [Algebra ℂ R] [IsDomain R]
    [CommRing S] [Algebra ℂ S] [IsDomain S]
    [CommRing T] [IsDomain T]
    (left : A →ₗ[ℂ] R) (right : A →ₗ[ℂ] S)
    (x : R) (y : S) (hx : x ≠ 0) (hy : y ≠ 0)
    (f : R →+* T) (g : S →+* T)
    (u l a : T) (j : ℕ)
    (s : vanishing left x j) (t : vanishing right y j)
    (b : R) (c : S)
    (hx' : f x ≠ 0) (hxy : f x = u * g y)
    (hs : f (left s.val) = l * g (right t.val))
    (hc : f b * l = a * g c * u ^ j) :
    f (b * divide left x hx j s) = a * g (c * divide right y hy j t) := by
  apply mul_left_cancel₀ (pow_ne_zero j hx')
  rw [divide_spec left x hx j s, divide_spec right y hy j t,
    map_mul, map_pow, map_mul, map_pow] at hs
  rw [map_mul, map_mul]
  calc
    _ = f b * ((f x)^j * f (divide left x hx j s)) := by ring
    _ = (f b * l) * ((g y)^j * g (divide right y hy j t)) := by rw [hs]; ring
    _ = _ := by rw [hc, hxy, mul_pow]; ring

end Q473Plus.Volume.Cartier
