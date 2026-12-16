import Q484.Crystal.TraceSingular
import Q484.Crystal.TraceQuadraticBasis
import Q484.Crystal.TraceShear
import Q484.Crystal.TraceLeadingDegree
import Q484.Crystal.TracePolynomialPole
import Q484.Crystal.TraceLocal

namespace Q484.Crystal
open WeierstrassCurve
variable {L U : Type*} [Field L] [Infinite L] [Field U] [Algebra L U]

set_option maxHeartbeats 1000000 in
theorem trace_quadratic_impossible (W : WeierstrassCurve L) [W.IsElliptic]
    (f : U →ₐ[L] LaurentSeries L) (x y t : U)
    (ox : (f x).order = -2) (oy : (f y).order = -3)
    (a b c d e g : L) (ha : a ≠ 0) (hd : d ≠ 0)
    (hx : x = algebraMap L U a*t^2 + algebraMap L U b*t + algebraMap L U c)
    (hy : y = t*(algebraMap L U d*x + algebraMap L U e) + algebraMap L U g)
    (h : y^2 + algebraMap L U W.a₁*x*y + algebraMap L U W.a₃*y =
      x^3 + algebraMap L U W.a₂*x^2 + algebraMap L U W.a₄*x + algebraMap L U W.a₆) :
    False := by
  have he : algebraMap L U a * (y - algebraMap L U g)^2 +
      algebraMap L U b * (algebraMap L U d*x+algebraMap L U e)*(y-algebraMap L U g) +
      (algebraMap L U c-x)*(algebraMap L U d*x+algebraMap L U e)^2 = 0 := by
    rw [hy]
    linear_combination -(algebraMap L U d*x+algebraMap L U e)^2 * hx
  have eq := trace_quadratic_basis f x y ox oy
    (d^2-a) (-a*W.a₂-c*d^2+2*d*e) (-a*W.a₄+b*d*g-2*c*d*e+e^2)
    (-a*W.a₆-a*g^2+b*e*g-c*e^2) (a*W.a₁-b*d) (a*W.a₃+2*a*g-b*e)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := eq (by
    simp only [map_sub,map_add,map_pow,map_mul,map_neg,map_ofNat]
    linear_combination algebraMap L U a * h - he)
  apply trace_singular_mul W a b c d e g ha hd
  intro r s
  linear_combination r^3 * h₁ + r^2 * h₂ + r * h₃ + h₄ + r*s*h₅ + s*h₆

theorem trace_no_simple (W : WeierstrassCurve L) [W.IsElliptic]
    (f : U →ₐ[L] LaurentSeries L) (R : Subalgebra L U)
    (regular : ∀ u ∈ R, (∀ i : ℤ, i < 0 → (f u).coeff i = 0) →
      ∃ b : L, u = algebraMap L U b)
    (x y : U) (hx : x ∈ R) (hy : y ∈ R)
    (ox : (f x).order = -2) (oy : (f y).order = -3)
    (h : y^2 + algebraMap L U W.a₁*x*y + algebraMap L U W.a₃*y =
      x^3 + algebraMap L U W.a₂*x^2 + algebraMap L U W.a₄*x + algebraMap L U W.a₆) :
    ∀ t ∈ traceFiltration R.toSubmodule (localCoeff f) 1, ∃ b : L, t = algebraMap L U b := by
  intro t ht
  by_cases hn : 0 ≤ (f t).order
  · exact regular t ht.1 fun i hi => HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have ot : (f t).order = -1 := by
    by_contra hne
    have hz : (f t).coeff (f t).order = 0 := ht.2 _ (by norm_num; omega)
    have he := HahnSeries.coeff_order_eq_zero.mp hz
    rw [he,HahnSeries.order_zero] at hn
    exact hn le_rfl
  obtain ⟨a,b,c,ex⟩ := trace_quadratic_pole f R regular t ht.1 ot x hx ox.ge
  obtain ⟨d,e,i,g,ey⟩ := trace_cubic_pole f R regular t ht.1 ot y hy oy.ge
  have ha := trace_quadratic_leading f t x a b c ot ox ex
  have hd := trace_cubic_leading f t y d e i g ot oy ey
  obtain ⟨k,l,m,n,z,V,hV,hk,ez,et,hz⟩ := trace_shear W a b c d e i g ha hd t x y ex ey h
  have oz : (f z).order = -3 := by rw [ez]; exact trace_order_sub_scalar f x y l ox oy
  exact (trace_quadratic_impossible V f x z t ox oz a b c k m n ha hk ex et hz).elim

end Q484.Crystal
