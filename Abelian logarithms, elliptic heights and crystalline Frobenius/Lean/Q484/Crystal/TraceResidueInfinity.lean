import Q484.Crystal.TraceChangeResidue

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing

variable {L B : Type*} [Field L] [CommRing B]

private def traceLineB (E : WeierstrassCurve B) (a u : B) :=
  1 + E.a₁*u - (3*a + E.a₂)*u^2

private def traceLineC (E : WeierstrassCurve B) (a b u : B) :=
  2*b + E.a₁*a + E.a₃ + u*(E.a₁*b - 3*a^2 - 2*E.a₂*a - E.a₄)

private theorem trace_line_root (E : WeierstrassCurve L) (a b u t : L)
    (ht : t ≠ 0) (hp : E.toAffine.Equation (a + u*t) (b + t))
    (hq : E.toAffine.Equation a b) :
    u^3*t^2 = traceLineB E a u*t + traceLineC E a b u := by
  rw [equation_iff] at hp hq
  apply mul_left_cancel₀ ht
  unfold traceLineB traceLineC
  linear_combination hq - hp

private theorem trace_line_other (E : WeierstrassCurve L) (a b u t z : L)
    (ht : t ≠ 0) (hp : E.toAffine.Equation (a + u*t) (b + t))
    (hq : E.toAffine.Equation a b)
    (hz : z * (traceLineB E a u + traceLineC E a b u * t⁻¹) = -traceLineC E a b u) :
    u^3 * z = traceLineB E a u - u^3*t := by
  have h := trace_line_root E a b u t ht hp hq
  have e : traceLineB E a u + traceLineC E a b u * t⁻¹ = u^3*t := by
    field_simp
    linear_combination -h
  rw [e] at hz
  apply mul_left_cancel₀ ht
  linear_combination hz + h

variable [DecidableEq L]

private theorem trace_line_coords (E : WeierstrassCurve L) (a b x y u z : L)
    (hx : x ≠ a) (hy : y ≠ b) (hu : u = (x-a)/(y-b))
    (hp : E.toAffine.Nonsingular x y) (hq : E.toAffine.Nonsingular a b)
    (hz : z * (traceLineB E a u + traceLineC E a b u * (y-b)⁻¹) = -traceLineC E a b u) :
    let s := E.toAffine.slope x a y b
    E.toAffine.addX x a s = a + u*z ∧
      E.toAffine.addY x a y s = E.toAffine.negY (a + u*z) (b+z) := by
  have ht := sub_ne_zero.mpr hy
  have un : u ≠ 0 := by rw [hu]; exact div_ne_zero (sub_ne_zero.mpr hx) ht
  have ex : a + u*(y-b) = x := by rw [hu,div_mul_cancel₀ _ ht]; ring
  have ep : E.toAffine.Equation (a + u*(y-b)) (b+(y-b)) := by
    rw [ex,show b+(y-b) = y by ring]
    exact hp.1
  have er := trace_line_other E a b u (y-b) z ht ep hq.1 hz
  unfold traceLineB at er
  have es : E.toAffine.slope x a y b = u⁻¹ := by
    rw [slope_of_X_ne hx,hu,inv_div]
  have ex' : E.toAffine.addX x a u⁻¹ = a + u*z := by
    unfold addX
    change (u⁻¹)^2 + E.a₁*u⁻¹ - E.a₂ - x - a = a + u*z
    field_simp
    linear_combination -er + u^2 * ex
  dsimp only
  rw [es,addY,negAddY,ex']
  refine ⟨rfl,?_⟩
  congr 1
  field_simp
  linear_combination ex

variable {k : Type*} [Field k]

set_option maxHeartbeats 800000 in
theorem trace_residue_infinity_aux (i : B →+* L) (r : B →+* k) [IsLocalHom r]
    (E : WeierstrassCurve B)
    (red : (E.map i).toAffine.Point → (E.map r).toAffine.Point)
    (hr : TracePointResidue i r (E.map i) (E.map r) red)
    (x y : L) (a b : B) (hp : (E.map i).toAffine.Nonsingular x y)
    (hq : (E.map i).toAffine.Nonsingular (i a) (i b))
    (hx : x ≠ i a) (hy : y ≠ i b) (u v : B)
    (hu : i u = (x-i a)/(y-i b)) (hv : i v = (y-i b)⁻¹)
    (ru : r u = 0) (rv : r v = 0) :
    red (Point.some _ _ hp + Point.some _ _ hq) = red (Point.some _ _ hq) := by
  let D := traceLineB E a u + traceLineC E a b u * v
  have rd : r D = 1 := by simp [D,traceLineB,ru,rv]
  have hd : IsUnit D := isUnit_of_map_unit r _ (by rw [rd]; exact isUnit_one)
  let z := -traceLineC E a b u * (↑(hd.unit⁻¹) : B)
  have hz : z * D = -traceLineC E a b u := by
    unfold z
    rw [mul_assoc,show (↑(hd.unit⁻¹) : B) * D = 1 from hd.unit.inv_val,mul_one]
  have rz := congrArg r hz
  rw [map_mul,rd,mul_one,map_neg] at rz
  have iz := congrArg i hz
  simp only [D,traceLineB,traceLineC,map_add,map_mul,map_sub,map_neg,map_pow,
    map_one,map_ofNat,hv] at iz
  obtain ⟨ex,ey⟩ := trace_line_coords (E.map i) (i a) (i b) x y (i u) (i z)
    hx hy hu hp hq iz
  have hn : ¬ (x = i a ∧ y = (E.map i).toAffine.negY (i a) (i b)) := fun h => hx h.1
  have h := nonsingular_add hp hq hn
  rw [ex,ey,← map_mul,← map_add,← map_add, map_negY] at h
  have eq : Point.some _ _ hp + Point.some _ _ hq = Point.some _ _ h := by
    rw [Point.add_some hn,Point.some.injEq,ex,ey,← map_mul,← map_add,← map_add,map_negY]
    exact ⟨rfl,rfl⟩
  obtain ⟨_,er⟩ := hr.integral _ _ h
  obtain ⟨_,eqr⟩ := hr.integral a b hq
  rw [eq,er,eqr,Point.some.injEq]
  simp only [negY,map_neg,map_add,map_mul,map_sub,ru,zero_mul,add_zero,rz]
  constructor
  · exact True.intro
  · simp only [traceLineC,map_add,map_mul,map_sub,map_pow,map_ofNat,ru,zero_mul]
    ring

theorem trace_residue_infinity_of_ratios (i : B →+* L) (r : B →+* k) [IsLocalHom r]
    (E : WeierstrassCurve B) [(E.map i).IsElliptic]
    (red : (E.map i).toAffine.Point → (E.map r).toAffine.Point)
    (hr : TracePointResidue i r (E.map i) (E.map r) red)
    (ratios : ∀ x y : L, (E.map i).toAffine.Nonsingular x y →
      (¬ ∃ a b : B, i a = x ∧ i b = y) → ∀ a b : B,
      x ≠ i a ∧ y ≠ i b ∧ ∃ u v : B, i u = (x-i a)/(y-i b) ∧
        i v = (y-i b)⁻¹ ∧ r u = 0 ∧ r v = 0)
    (P Q : (E.map i).toAffine.Point) (hp : red P = 0) (hq : red Q ≠ 0) :
    red (P+Q) = red Q := by
  classical
  cases P with
  | zero => exact congrArg red (zero_add Q)
  | some x y h =>
    have hn : ¬ ∃ a b : B, i a = x ∧ i b = y := by
      rintro ⟨a,b,rfl,rfl⟩
      obtain ⟨_,he⟩ := hr.integral a b h
      rw [he] at hp
      cases hp
    cases Q with
    | zero => exact (hq hr.origin).elim
    | some c d g =>
      obtain ⟨a,b,rfl,rfl⟩ := not_not.mp (fun e => hq (hr.nonintegral c d g e))
      obtain ⟨hx,hy,u,v,hu,hv,ru,rv⟩ := ratios x y h hn a b
      exact trace_residue_infinity_aux i r E red hr x y a b h g hx hy u v hu hv ru rv

end Q484.Crystal




