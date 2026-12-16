import Mathlib

namespace Q484.Crystal

variable {K : Type*} [Field K]

/-- Values at two uniformizing lifts and their sum. The last equality is
the Weierstrass zeta addition formula in the short coordinates. -/
def TraceSlopeRep (E : WeierstrassCurve.Affine K)
    (x₁ y₁ x₂ y₂ d₁ d₂ d₃ : K) : Prop :=
  ∃ t₁ t₂ ζ₁ ζ₂ ζ₃ : K,
    d₁ = t₁ - ζ₁ - E.a₁ / 2 ∧
    d₂ = t₂ - ζ₂ - E.a₁ / 2 ∧
    d₃ = t₁ + t₂ - ζ₃ - E.a₁ / 2 ∧
    ζ₃ - ζ₁ - ζ₂ =
      ((2*y₁ + E.a₁*x₁ + E.a₃) - (2*y₂ + E.a₁*x₂ + E.a₃)) /
        (2*((x₁ + E.b₂/12) - (x₂ + E.b₂/12)))

theorem trace_slope_rep_of_functions (E : WeierstrassCurve.Affine K)
    (X Y ζ : K → K) (z w t₁ t₂ x₁ y₁ x₂ y₂ : K)
    (hz : X z = x₁ + E.b₂/12) (hw : X w = x₂ + E.b₂/12)
    (hyz : Y z = 2*y₁ + E.a₁*x₁ + E.a₃) (hyw : Y w = 2*y₂ + E.a₁*x₂ + E.a₃)
    (add : ζ (z+w) - ζ z - ζ w = (Y z - Y w)/(2*(X z - X w))) :
    TraceSlopeRep E x₁ y₁ x₂ y₂ (t₁ - ζ z - E.a₁/2) (t₂ - ζ w - E.a₁/2)
      (t₁ + t₂ - ζ (z+w) - E.a₁/2) := by
  exact ⟨t₁,t₂,ζ z,ζ w,ζ (z+w),rfl,rfl,rfl,by rwa [hz,hw,hyz,hyw] at add⟩

theorem trace_slope_zeta [CharZero K] (E : WeierstrassCurve.Affine K)
    (x₁ y₁ x₂ y₂ t₁ t₂ ζ₁ ζ₂ ζ₃ : K) (hx : x₁ ≠ x₂)
    (hz : ζ₃ - ζ₁ - ζ₂ =
      ((2*y₁ + E.a₁*x₁ + E.a₃) - (2*y₂ + E.a₁*x₂ + E.a₃)) /
        (2*((x₁ + E.b₂/12) - (x₂ + E.b₂/12)))) :
    t₁ + t₂ - ζ₃ - E.a₁/2 =
      (t₁ - ζ₁ - E.a₁/2) + (t₂ - ζ₂ - E.a₁/2) - (y₁-y₂)/(x₁-x₂) := by
  have h : ζ₃ - ζ₁ - ζ₂ = (y₁-y₂)/(x₁-x₂) + E.a₁/2 := by
    rw [hz, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
    field_simp [sub_ne_zero.mpr hx]
    <;> ring
  linear_combination -h

theorem trace_slope_zeta_pair [CharZero K] (E : WeierstrassCurve.Affine K)
    (x₁ y₁ x₂ y₂ d₁ d₂ d₃ : K) (hx : x₁ ≠ x₂)
    (repr : TraceSlopeRep E x₁ y₁ x₂ y₂ d₁ d₂ d₃) :
    d₃ = d₁ + d₂ - (y₁-y₂)/(x₁-x₂) := by
  obtain ⟨t₁,t₂,ζ₁,ζ₂,ζ₃,rfl,rfl,rfl,hz⟩ := repr
  exact trace_slope_zeta E x₁ y₁ x₂ y₂ t₁ t₂ ζ₁ ζ₂ ζ₃ hx hz

/-- Only the long coordinates and the shifted additive coordinates
have to descend to the coefficient field. -/
theorem trace_slope_zeta_map {L : Type*} [Field L] [CharZero L]
    (E : WeierstrassCurve.Affine K) (i : K →+* L)
    (x₁ y₁ x₂ y₂ d₁ d₂ d₃ : K) (hx : x₁ ≠ x₂)
    (repr : TraceSlopeRep (E.map i) (i x₁) (i y₁) (i x₂) (i y₂) (i d₁) (i d₂) (i d₃)) :
    d₃ = d₁ + d₂ - (y₁-y₂)/(x₁-x₂) := by
  apply i.injective
  simp only [map_sub, map_add, map_div₀]
  exact trace_slope_zeta_pair (E.map i) _ _ _ _ _ _ _ (i.injective.ne hx) repr

end Q484.Crystal
