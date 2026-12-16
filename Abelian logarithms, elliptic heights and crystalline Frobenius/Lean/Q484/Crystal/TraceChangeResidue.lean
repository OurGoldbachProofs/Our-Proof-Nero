import Q484.Crystal.TraceChangeRational

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine

variable {B L k : Type*} [CommRing B] [Field L] [Field k]
    (i : B →+* L) (r : B →+* k)

structure TracePointResidue (W : WeierstrassCurve L) (D : WeierstrassCurve k)
    (red : W.toAffine.Point → D.toAffine.Point) : Prop where
  origin : red .zero = .zero
  nonintegral : ∀ x y : L, ∀ h : W.toAffine.Nonsingular x y,
    (¬ ∃ a b : B, i a = x ∧ i b = y) → red (.some x y h) = .zero
  integral : ∀ a b : B, ∀ h : W.toAffine.Nonsingular (i a) (i b),
    ∃ hd : D.toAffine.Nonsingular (r a) (r b), red (.some (i a) (i b) h) = .some _ _ hd

theorem TracePointResidue.zero_iff {W : WeierstrassCurve L} {D : WeierstrassCurve k}
    {red : W.toAffine.Point → D.toAffine.Point} (hw : TracePointResidue i r W D red)
    (P : W.toAffine.Point) :
    red P = .zero ↔ P = .zero ∨
      ¬ ∃ a b : B, i a = affineCoords W.toAffine P false ∧ i b = affineCoords W.toAffine P true := by
  cases P with
  | zero => exact ⟨fun _ => Or.inl rfl, fun _ => hw.origin⟩
  | some x y h =>
    constructor
    · intro hz
      right
      change ¬ ∃ a b : B, i a = x ∧ i b = y
      rintro ⟨a,b,rfl,rfl⟩
      obtain ⟨hd,e⟩ := hw.integral a b h
      rw [e] at hz
      cases hz
    · rintro (e|e)
      · cases e
      · exact hw.nonintegral x y h e

private theorem trace_change_x_map (v : VariableChange B) (a : B) :
    i ((↑(v.u⁻¹) : B)^2 * (a - v.r)) = traceChangeX (v.map i) (i a) := by
  rw [map_mul,map_pow,map_sub] <;> rfl

private theorem trace_change_y_map (v : VariableChange B) (a b : B) :
    i ((↑(v.u⁻¹) : B)^3 * (b - v.s * (a - v.r) - v.t)) =
      traceChangeY (v.map i) (i a) (i b) := by
  simp only [map_mul,map_pow,map_sub] <;> rfl

theorem trace_change_integral_iff (v : VariableChange B) (x y : L) :
    (∃ a b : B, i a = traceChangeX (v.map i) x ∧ i b = traceChangeY (v.map i) x y) ↔
      ∃ a b : B, i a = x ∧ i b = y := by
  constructor
  · rintro ⟨a,b,ha,hb⟩
    refine ⟨(v.u : B)^2 * a + v.r,
      (v.u : B)^3 * b + v.s * ((v.u : B)^2 * a) + v.t, ?_, ?_⟩
    · rw [map_add,map_mul,map_pow,ha]
      change ((v.map i).u : L)^2 * ((↑((v.map i).u⁻¹) : L)^2 * (x - (v.map i).r)) +
        (v.map i).r = x
      rw [← mul_assoc,← mul_pow,Units.mul_inv,one_pow,one_mul,sub_add_cancel]
    · simp only [map_add,map_mul,map_pow,ha,hb]
      let w := v.map i
      change (w.u : L)^3 * ((↑(w.u⁻¹) : L)^3 * (y - w.s * (x - w.r) - w.t)) +
        w.s * ((w.u : L)^2 * ((↑(w.u⁻¹) : L)^2 * (x - w.r))) + w.t = y
      rw [← mul_assoc ((w.u : L)^3),← mul_pow,Units.mul_inv,one_pow,one_mul,
        ← mul_assoc ((w.u : L)^2),← mul_pow,Units.mul_inv,one_pow,one_mul]
      ring
  · rintro ⟨a,b,rfl,rfl⟩
    exact ⟨_,_,trace_change_x_map i v a,trace_change_y_map i v a b⟩

theorem trace_change_point_residue (W : WeierstrassCurve L) [W.IsElliptic]
    (D : WeierstrassCurve k) (v : VariableChange B) (hv : v.map r = 1)
    (redW : W.toAffine.Point → D.toAffine.Point)
    (redE : (v.map i • W).toAffine.Point → D.toAffine.Point)
    (hw : TracePointResidue i r W D redW)
    (he : TracePointResidue i r (v.map i • W) D redE) (P : W.toAffine.Point) :
    redE (traceChangePoint W (v.map i) P) = redW P := by
  cases P with
  | zero => exact he.origin.trans hw.origin.symm
  | some x y h =>
    by_cases hi : ∃ a b : B, i a = x ∧ i b = y
    · obtain ⟨a,b,rfl,rfl⟩ := hi
      obtain ⟨hd,hd'⟩ := hw.integral a b h
      let X := (↑(v.u⁻¹) : B)^2 * (a - v.r)
      let Y := (↑(v.u⁻¹) : B)^3 * (b - v.s * (a - v.r) - v.t)
      have ex : i X = traceChangeX (v.map i) (i a) := trace_change_x_map i v a
      have ey : i Y = traceChangeY (v.map i) (i a) (i b) := trace_change_y_map i v a b
      have hxy : (v.map i • W).toAffine.Nonsingular (i X) (i Y) := by
        rw [ex,ey]
        exact (trace_change_iff W (v.map i) _ _).mpr h
      obtain ⟨ht,ht'⟩ := he.integral X Y hxy
      have eq : traceChangePoint W (v.map i) (.some _ _ h) = Point.some _ _ hxy := by
        rw [traceChangePoint,Point.some.injEq]
        exact ⟨ex.symm,ey.symm⟩
      rw [eq,ht',hd',Point.some.injEq]
      unfold X Y
      rw [trace_change_x_map,trace_change_y_map,hv]
      simp [traceChangeX,traceChangeY,VariableChange.one_def]
    · rw [hw.nonintegral x y h hi]
      exact he.nonintegral _ _ ((trace_change_iff W (v.map i) _ _).mpr h)
        (fun e => hi ((trace_change_integral_iff i v x y).mp e))

theorem trace_change_to_residue [DecidableEq L] [IsAlgClosed L] [Infinite L]
    (W E : WeierstrassCurve L) [W.IsElliptic] (D : WeierstrassCurve k)
    (v : VariableChange B) (hv : v.map r = 1) (e : v.map i • W = E)
    (redW : W.toAffine.Point → D.toAffine.Point)
    (redE : E.toAffine.Point → D.toAffine.Point)
    (hw : TracePointResidue i r W D redW) (he : TracePointResidue i r E D redE)
    (P : W.toAffine.Point) :
    redE (traceChangeTo W (v.map i) E e P) = redW P := by
  subst E
  exact trace_change_point_residue i r W D v hv redW redE hw he P

end Q484.Crystal


