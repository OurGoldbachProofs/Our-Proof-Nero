import Q484.Signed.SigmaOriginDerivatives
import Q484.Crystal.TraceExpansionPoint

namespace Q484.Signed
open PowerSeries WeierstrassCurve.Affine Q484.Crystal

variable {K U : Type*} [NormedField K] [CharZero K] [Field U] [Algebra K U]

set_option maxHeartbeats 1500000 in
private theorem sigma_chord_derivatives (D : Derivation K (LaurentSeries K) (LaurentSeries K))
    (A B C x y u v r s : (LaurentSeries K))
    (da : D A = 0) (db : D B = 0) (dc : D C = 0) (du : D u = 0) (dv : D v = 0)
    (nx : x ≠ u) (ns : s ≠ 0)
    (dx : D x = 2*y) (dy : D y = 3*x^2 + 2*A*x + B)
    (h : y^2 = x^3 + A*x^2 + B*x + C)
    (p : v^2 = u^3 + A*u^2 + B*u + C)
    (q : s^2 = r^3 + A*r^2 + B*r + C)
    (e : (r + A + x + u) * (x-u)^2 = (y-v)^2)
    (f : (s+y)*(x-u) = (y-v)*(x-r)) :
    D r = 2*s ∧ D s = 3*r^2 + 2*A*r + B := by
  have aux : (3*x^2 + 2*A*x + B)*(x-u) - 2*y*(y-v) = (x-r)*(x-u)^2 := by
    linear_combination e - h + p
  have dr : D r = 2*s := by
    have t := congrArg D e
    simp only [pow_two,Derivation.leibniz,smul_eq_mul,map_add,map_sub,dx,dy,da,du,dv] at t
    apply mul_right_cancel₀ (pow_ne_zero 3 (sub_ne_zero.mpr nx))
    linear_combination (x-u) * t - 4*y*e + 2*(y-v)*aux - 2*(x-u)^2*f
  refine ⟨dr,?_⟩
  have t := congrArg D q
  simp only [pow_succ r 2,pow_two,Derivation.leibniz,smul_eq_mul,map_add,dr,da,db,dc] at t
  have h2 : (2 : (LaurentSeries K)) ≠ 0 := by
    have hn : algebraMap K (LaurentSeries K) (2 : K) ≠ 0 := fun he =>
      (show (2 : K) ≠ 0 by norm_num) ((algebraMap K (LaurentSeries K)).injective (he.trans (map_zero _).symm))
    simpa only [map_ofNat] using hn
  apply mul_right_cancel₀ (mul_ne_zero h2 ns)
  linear_combination t

set_option maxHeartbeats 1600000 in
theorem sigma_chart_derivatives (D : Derivation K (LaurentSeries K) (LaurentSeries K))
    (hD : ∀ u : PowerSeries K, D (algebraMap (PowerSeries K) (LaurentSeries K) u) =
      algebraMap (PowerSeries K) (LaurentSeries K) (derivative u))
    (E : WeierstrassCurve K) (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    {v : PowerSeries K} (d : SigmaFormalChart E v)
    (F : E.toAffine.Point → U →ₐ[K] LaurentSeries K) (x y : U)
    (ox : (F 0 x).order = -2) (oy : (F 0 y).order = -3)
    (src : y^2 + algebraMap K U E.a₁*x*y + algebraMap K U E.a₃*y =
      x^3 + algebraMap K U E.a₂*x^2 + algebraMap K U E.a₄*x + algebraMap K U E.a₆)
    (hx : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F 0 x =
      algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * v))
    (ht : -(F 0 x)/F 0 y = algebraMap (PowerSeries K) (LaurentSeries K) d.t)
    (chord : ∀ a b : K, ∀ h : E.toAffine.Nonsingular a b,
      chordEquations (E.map (algebraMap K (LaurentSeries K))) (F 0 x) (F 0 y)
        (algebraMap K (LaurentSeries K) a) (algebraMap K (LaurentSeries K) b)
        (F (Point.some a b h) x) (F (Point.some a b h) y))
    (q : E.toAffine.Point) :
    D (F q x) = 2*F q y ∧ D (F q y) = 3*(F q x)^2 +
      2*algebraMap K (LaurentSeries K) E.a₂*F q x + algebraMap K (LaurentSeries K) E.a₄ := by
  have origin := sigma_origin_derivatives D hD E d (F 0 x) (F 0 y) ox oy hx ht
  cases q with
  | zero => exact origin
  | some a b h =>
    have hn : F 0 x ≠ algebraMap K (LaurentSeries K) a := by
      intro he
      have hr : 0 ≤ (F 0 x).order := by
        rw [he]
        exact trace_expansion_regular _ _ (trace_expansion_point _ a (Or.inl (sub_self _)))
      omega
    have ny : y ≠ 0 := by intro e; rw [e,map_zero,HahnSeries.order_zero] at oy; omega
    have eq (P : E.toAffine.Point) := congrArg (F P) src
    have hp := h.1.map (algebraMap K (LaurentSeries K))
    rw [equation_iff] at hp
    have hc := chord a b h
    simp only [chordEquations,WeierstrassCurve.map,h1,h3,map_zero,map_add,map_mul,map_pow,
      AlgHom.commutes,zero_mul,add_zero] at hp hc eq
    have const (c : K) : D (algebraMap K (LaurentSeries K) c) = 0 :=
      Derivation.map_algebraMap _ _
    refine sigma_chord_derivatives (K := K) D _ _ _ (F 0 x) (F 0 y) _ _ (F (Point.some a b h) x) (F (Point.some a b h) y) (const E.a₂) (const E.a₄)
      (const E.a₆) (const a) (const b) hn (fun e => ny ((F (Point.some a b h)).injective (e.trans (map_zero _).symm)))
      origin.1 origin.2 (eq 0) hp (eq (Point.some a b h)) hc.1 hc.2

end Q484.Signed



