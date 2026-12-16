import Q484.Signed.SigmaChartDerivatives

namespace Q484.Signed

set_option maxHeartbeats 3000000 in
theorem cm_sum_derivative_x {K L : Type*} [Field K] [Field L] [Algebra K L] [Module K L]
    (D : Derivation K L L) (a b A B C x y u v r s : L)
    (da : D A = 0)
    (nx : x ≠ u)
    (dx : D x = a*(2*y)) (dy : D y = a*(3*x^2 + 2*A*x + B))
    (du : D u = b*(2*v)) (dv : D v = b*(3*u^2 + 2*A*u + B))
    (h : y^2 = x^3 + A*x^2 + B*x + C)
    (p : v^2 = u^3 + A*u^2 + B*u + C)
    (e : (r + A + x + u) * (x-u)^2 = (y-v)^2)
    (f : (s+y)*(x-u) = (y-v)*(x-r)) :
    D r = (a+b)*(2*s) := by
  have aux : (3*x^2 + 2*A*x + B)*(x-u) - 2*y*(y-v) = (x-r)*(x-u)^2 := by
    linear_combination e - h + p
  have aux' : (3*u^2 + 2*A*u + B)*(u-x) - 2*v*(v-y) = (u-r)*(u-x)^2 := by
    linear_combination e - p + h
  have f' : (s+v)*(u-x) = (v-y)*(u-r) := by linear_combination -f
  have dr : D r = (a+b)*(2*s) := by
    have t := congrArg D e
    simp only [pow_two,Derivation.leibniz,smul_eq_mul,map_add,map_sub,dx,dy,da,du,dv] at t
    apply mul_right_cancel₀ (pow_ne_zero 3 (sub_ne_zero.mpr nx))
    linear_combination (x-u) * t - 4*a*y*e + 2*a*(y-v)*aux - 2*a*(x-u)^2*f +
      4*b*v*e - 2*b*(v-y)*aux' + 2*b*(u-x)^2*f'
  exact dr

set_option maxHeartbeats 3000000 in
theorem cm_sum_derivative {K L : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]
    (D : Derivation K L L) (a b A B C x y u v r s : L)
    (da : D A = 0) (db : D B = 0) (dc : D C = 0)
    (nx : x ≠ u) (ns : s ≠ 0)
    (dx : D x = a*(2*y)) (dy : D y = a*(3*x^2 + 2*A*x + B))
    (du : D u = b*(2*v)) (dv : D v = b*(3*u^2 + 2*A*u + B))
    (h : y^2 = x^3 + A*x^2 + B*x + C)
    (p : v^2 = u^3 + A*u^2 + B*u + C)
    (q : s^2 = r^3 + A*r^2 + B*r + C)
    (e : (r + A + x + u) * (x-u)^2 = (y-v)^2)
    (f : (s+y)*(x-u) = (y-v)*(x-r)) :
    D r = (a+b)*(2*s) ∧ D s = (a+b)*(3*r^2 + 2*A*r + B) := by
  have dr := cm_sum_derivative_x D a b A B C x y u v r s da nx dx dy du dv h p e f
  refine ⟨dr,?_⟩
  have t := congrArg D q
  simp only [pow_succ r 2,pow_two,Derivation.leibniz,smul_eq_mul,map_add,dr,da,db,dc] at t
  apply mul_right_cancel₀ (mul_ne_zero (show (2 : L) ≠ 0 by norm_num) ns)
  linear_combination t

end Q484.Signed


