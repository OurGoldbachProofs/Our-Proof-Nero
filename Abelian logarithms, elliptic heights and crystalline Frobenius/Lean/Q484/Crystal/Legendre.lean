import Mathlib

namespace Q484.Crystal

/-! Legendre corollary, lines 3258–3302. The differential identities are
in the function field. Passing to de Rham classes, analytic constancy on a
disk and identification of horizontal transport are separate inputs. -/

section
variable {R : Type*} [CommRing R] (D : R →+ R)
  (prodRule : ∀ a b, D (a * b) = D a * b + a * D b)

include prodRule in
theorem legendre_wronskian_deriv (f g t : R)
    (hf : D (D f) = -(t * (t - 1)) * f)
    (hg : D (D g) = -(t * (t - 1)) * g) :
    D (f * D g - g * D f) = 0 := by
  rw [map_sub, prodRule, prodRule g, hf, hg]
  ring

include prodRule in
theorem legendre_wronskian {K : Type*} [CommRing K]
    (center endpoint : R →+* K)
    (constant : ∀ a, D a = 0 → endpoint a = center a)
    (f g t : R) (hf : D (D f) = -(t * (t - 1)) * f)
    (hg : D (D g) = -(t * (t - 1)) * g)
    (f0 : center f = 1) (g0 : center g = 0) (dg0 : center (D g) = 1) :
    endpoint f * endpoint (D g) - endpoint g * endpoint (D f) = 1 := by
  have h := constant _ (legendre_wronskian_deriv D prodRule f g t hf hg)
  simpa only [map_sub, map_mul, f0, g0, dg0, one_mul, zero_mul, sub_zero] using h

-- D acts on the coefficient ring and on the representative of omega.
include prodRule in
theorem legendre_second_representative (x t w : R)
    (hx : D x = 0) (ht : D t = 2 * t * (t - 1))
    (hw : (x - t) * D w = t * (t - 1) * w) :
    D ((x - t) * w) = -(t * (t - 1)) * w := by
  rw [prodRule, map_sub, hx, ht, hw]
  ring
end

-- Contract the exact differential with 2y ∂/∂x, dual to omega.
theorem legendre_exact_differential {K : Type*} [Field K] [CharZero K]
    (D : K →+ K) (prodRule : ∀ a b, D (a * b) = D a * b + a * D b)
    (x t y : K) (hne : x - t ≠ 0) (hy : y ≠ 0)
    (curve : y * y = x * (x - 1) * (x - t))
    (hx : D x = 2 * y) (ht : D t = 0) :
    D (y / (x - t)) = x - t - t * (t - 1) / (x - t) := by
  have h1 : D 1 = 0 := by
    have h := prodRule 1 1
    simp only [one_mul, mul_one] at h
    exact add_left_cancel (show D 1 + D 1 = D 1 + 0 by rw [add_zero]; exact h.symm)
  have h := congrArg D curve
  rw [prodRule, prodRule (x * (x - 1)), prodRule x, map_sub, map_sub, hx, ht, h1] at h
  have dy : D y = (2 * x - 1) * (x - t) + x * (x - 1) := by
    apply mul_left_cancel₀ hy
    linear_combination h / 2
  have q := congrArg D (div_mul_cancel₀ y hne)
  rw [prodRule, map_sub, hx, ht, dy] at q
  apply mul_right_cancel₀ hne
  rw [sub_mul, div_mul_cancel₀ _ hne]
  have r : y / (x - t) * (2 * y - 0) = 2 * x * (x - 1) := by
    rw [sub_zero, div_mul_eq_mul_div, div_eq_iff hne]
    linear_combination 2 * curve
  rw [r] at q
  linear_combination q

-- At fixed x the coefficient w of dx satisfies y*w = 1/2.
theorem legendre_omega_derivative {K : Type*} [Field K] [CharZero K]
    (D : K →+ K) (prodRule : ∀ a b, D (a * b) = D a * b + a * D b)
    (x t y w : K) (hy : y ≠ 0)
    (curve : y * y = x * (x - 1) * (x - t))
    (hx : D x = 0) (ht : D t = 2 * t * (t - 1))
    (hw : D (y * w) = 0) :
    (x - t) * D w = t * (t - 1) * w := by
  have h1 : D 1 = 0 := by
    have h := prodRule 1 1
    simp only [one_mul, mul_one] at h
    exact add_left_cancel (show D 1 + D 1 = D 1 + 0 by rw [add_zero]; exact h.symm)
  have h := congrArg D curve
  rw [prodRule, prodRule (x * (x - 1)), prodRule x, map_sub, map_sub, hx, ht, h1] at h
  rw [prodRule] at hw
  apply mul_left_cancel₀ (mul_ne_zero hy hy)
  linear_combination y * (x - t) * hw - (x - t) * w * h / 2 - t * (t - 1) * w * curve

-- Transport is given in the old basis by B⁻¹. The two displayed inverse
-- relations suffice even over a noncommutative matrix ring.
theorem legendre_change_basis {K : Type*} [CommRing K]
    (R R₀ R₀inv B Binv F : Matrix (Fin 2) (Fin 2) K)
    (e : K) (hr : R₀ * R₀inv = 1) (hb : B * Binv = 1)
    (transport : F * R₀ * B = R) :
    F * !![1, 0; e, 1] = R * Binv * R₀inv * !![1, 0; e, 1] := by
  rw [← transport, mul_assoc (F * R₀) B, hb, mul_one, mul_assoc F R₀, hr, mul_one]

end Q484.Crystal
