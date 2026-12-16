import Q484.Crystal.TraceZetaOdd

namespace Q484.Crystal

theorem trace_zeta_slope_derivative {K : Type*} [Field K] [CharZero K]
    (A B x y u v : K) (h : x ≠ u)
    (hx : y^2 = 4*x^3-A*x-B) (hu : v^2 = 4*u^3-A*u-B) :
    ((6*x^2-A/2)*(2*(x-u))-(y-v)*(2*y))/(2*(x-u))^2 =
      x - (((y-v)/(2*(x-u)))^2 - x - u) := by
  have ne := sub_ne_zero.mpr h
  field_simp
  linear_combination hu - hx

theorem trace_zeta_error_derivative (A B : ℂ) (X Y ζ : ℂ → ℂ) (z w : ℂ)
    (hx : (Y z)^2 = 4*(X z)^3-A*X z-B)
    (hu : (Y w)^2 = 4*(X w)^3-A*X w-B)
    (sep : X z ≠ X w)
    (dx : HasDerivAt X (Y z) z) (dy : HasDerivAt Y (6*(X z)^2-A/2) z)
    (dz : HasDerivAt ζ (-X z) z) (ds : HasDerivAt ζ (-X (z+w)) (z+w))
    (add : X (z+w) = ((Y z-Y w)/(2*(X z-X w)))^2 - X z - X w) :
    HasDerivAt (fun a => traceZetaError X Y ζ a w) 0 z := by
  have u := (hasDerivAt_id' z).add_const w
  have v := ds.comp z u
  have e := ((dy.sub_const (Y w)).div ((dx.sub_const (X w)).const_mul 2)
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr sep)))
  have t := (((v.sub dz).sub_const (ζ w)).sub e)
  have eq : -X (z+w)*1 - -X z -
      ((6*X z^2-A/2)*(2*(X z-X w))-(Y z-Y w)*(2*Y z))/(2*(X z-X w))^2 = 0 := by
    rw [trace_zeta_slope_derivative A B _ _ _ _ sep hx hu,add]
    ring
  rw [← eq]
  exact t

end Q484.Crystal
