import Q484.Crystal.TraceAtlasChord
import Q484.Signed.SigmaCoordinateField

namespace Q484.Signed
open Q484.Crystal WeierstrassCurve.Affine

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1500000 in
private theorem sigma_translate_derivatives {U : Type*} [Field U] [Algebra K U]
    (D : Derivation K U U) (A B C x y u v r s : U)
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
  have h2 : (2 : U) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap K U)
      (algebraMap K U).injective).mpr (two_ne_zero : (2 : K) ≠ 0)
  apply mul_right_cancel₀ (mul_ne_zero h2 ns)
  linear_combination t

variable [DecidableEq K] (E : WeierstrassCurve K) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (δ : Derivation K E.toAffine.FunctionField E.toAffine.FunctionField)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    (dx : δ (traceGenericX E.toAffine) = 2 * traceGenericY E.toAffine)
    (dy : δ (traceGenericY E.toAffine) = 3 * (traceGenericX E.toAffine)^2 +
      2 * algebraMap K E.toAffine.FunctionField E.a₂ * traceGenericX E.toAffine +
      algebraMap K E.toAffine.FunctionField E.a₄)

include h1 h3 dx dy in
set_option maxHeartbeats 1600000 in
theorem sigma_translation_dx (P : E.toAffine.Point) :
    δ (A.τ P (traceGenericX E.toAffine)) = A.τ P (δ (traceGenericX E.toAffine)) ∧
    δ (A.τ P (traceGenericY E.toAffine)) = A.τ P (δ (traceGenericY E.toAffine)) := by
  cases P with
  | zero =>
    have hzero : A.τ Point.zero = AlgHom.id K E.toAffine.FunctionField := A.zero
    rw [hzero]
    exact ⟨rfl,rfl⟩
  | some i j h =>
    have eq := (equation_iff ..).mp (trace_generic_nonsingular E.toAffine).1
    have eq' := congrArg (algebraMap K E.toAffine.FunctionField) ((equation_iff ..).mp h.1)
    obtain ⟨e,f⟩ := trace_atlas_chord A i j h
    simp only [WeierstrassCurve.map,WeierstrassCurve.toAffine,h1,h3,map_zero,zero_mul,add_zero,
      map_add,map_mul,map_pow] at eq eq' e f
    have q := congrArg (A.τ (Point.some i j h)) eq
    simp only [map_add,map_mul,map_pow,AlgHom.commutes] at q
    have ny : traceGenericY E.toAffine ≠ 0 := by
      intro hy
      have oy := A.oy
      rw [hy,map_zero,HahnSeries.order_zero] at oy
      omega
    have ns := (map_ne_zero_iff _ (A.τ (Point.some i j h)).injective).mpr ny
    rw [dx,dy]
    simp only [map_add,map_mul,map_pow,map_ofNat,AlgHom.commutes]
    exact sigma_translate_derivatives δ _ _ _ _ _ _ _ _ _ (δ.map_algebraMap E.a₂)
      (δ.map_algebraMap E.a₄) (δ.map_algebraMap E.a₆) (δ.map_algebraMap i) (δ.map_algebraMap j)
      (trace_ne_constant (A.F 0) A.ox i) ns dx dy eq eq' q e f

include h1 h3 dx dy in
theorem sigma_translation_deriv (P : E.toAffine.Point) (z : E.toAffine.FunctionField) :
    δ (A.τ P z) = A.τ P (δ z) := by
  obtain ⟨hx,hy⟩ := sigma_translation_dx E A δ h1 h3 dx dy P
  have gen : IntermediateField.adjoin K ({traceGenericX E.toAffine, traceGenericY E.toAffine} :
      Set E.toAffine.FunctionField) = ⊤ := sigma_function_field_gen E.toAffine
  have hz : z ∈ IntermediateField.adjoin K ({traceGenericX E.toAffine, traceGenericY E.toAffine} :
      Set E.toAffine.FunctionField) := by rw [gen]; trivial
  induction hz using IntermediateField.adjoin_induction with
  | mem a ha =>
    rcases Set.mem_insert_iff.mp ha with h | h
    · rw [h]; exact hx
    · rw [Set.mem_singleton_iff.mp h]; exact hy
  | algebraMap a =>
    rw [AlgHom.commutes, Derivation.map_algebraMap, map_zero]
  | add a b _ _ ha hb => rw [map_add (A.τ P), map_add δ, ha, hb, map_add δ, map_add (A.τ P)]
  | mul a b _ _ ha hb =>
    rw [map_mul (A.τ P), Derivation.leibniz, ha, hb, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
  | inv a _ ha =>
    rw [map_inv₀, Derivation.leibniz_inv, ha, Derivation.leibniz_inv]
    simp only [smul_eq_mul, map_mul, map_neg, map_pow, map_inv₀]

end Q484.Signed

