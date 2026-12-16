import Q484.Crystal.TraceChangeResidue

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve WeierstrassCurve.Affine

/-- Lift the chosen isomorphism, including its translation parameters.
Only the first parameter has to be a unit. -/
theorem lift_marking {B : Type*} [CommRing B] [IsLocalRing B]
    (v : VariableChange (ResidueField B)) :
    ∃ w : VariableChange B, w.map (residue B) = v := by
  obtain ⟨u,hu⟩ := residue_surjective (v.u : ResidueField B)
  obtain ⟨r,hr⟩ := residue_surjective v.r
  obtain ⟨s,hs⟩ := residue_surjective v.s
  obtain ⟨t,ht⟩ := residue_surjective v.t
  have unit : IsUnit u := (residue_ne_zero_iff_isUnit u).mp (by rw [hu]; exact v.u.ne_zero)
  refine ⟨⟨unit.unit,r,s,t⟩,?_⟩
  ext <;> simp [VariableChange.map, Units.coe_map,IsUnit.unit_spec,hu,hr,hs,ht]

/-- Commutation with reduction for an arbitrary integral change of
coordinates. The induced isomorphism downstairs need not be the identity. -/
theorem change_commutes_with_reduction {B L k : Type*} [CommRing B] [Field L] [Field k]
    (i : B →+* L) (r : B →+* k)
    (W : WeierstrassCurve L) [W.IsElliptic] (D : WeierstrassCurve k) [D.IsElliptic]
    (v : VariableChange B)
    (red : W.toAffine.Point → D.toAffine.Point)
    (red' : (v.map i • W).toAffine.Point → (v.map r • D).toAffine.Point)
    (hw : TracePointResidue i r W D red)
    (he : TracePointResidue i r (v.map i • W) (v.map r • D) red')
    (P : W.toAffine.Point) :
    red' (traceChangePoint W (v.map i) P) = traceChangePoint D (v.map r) (red P) := by
  cases P with
  | zero => rw [hw.origin]; exact he.origin
  | some x y h =>
    by_cases hi : ∃ a b : B, i a = x ∧ i b = y
    · obtain ⟨a,b,rfl,rfl⟩ := hi
      obtain ⟨hd,hd'⟩ := hw.integral a b h
      let X := (↑(v.u⁻¹) : B)^2 * (a - v.r)
      let Y := (↑(v.u⁻¹) : B)^3 * (b - v.s * (a - v.r) - v.t)
      have ex : i X = traceChangeX (v.map i) (i a) := by
        unfold X
        rw [map_mul,map_pow,map_sub] <;> rfl
      have ey : i Y = traceChangeY (v.map i) (i a) (i b) := by
        simp only [Y,map_mul,map_pow,map_sub] <;> rfl
      have hxy : (v.map i • W).toAffine.Nonsingular (i X) (i Y) := by
        rw [ex,ey]
        exact (trace_change_iff W (v.map i) _ _).mpr h
      obtain ⟨ht,ht'⟩ := he.integral X Y hxy
      have eq : traceChangePoint W (v.map i) (.some _ _ h) = Point.some _ _ hxy := by
        rw [traceChangePoint,Point.some.injEq]
        exact ⟨ex.symm,ey.symm⟩
      rw [eq,ht',hd',traceChangePoint,Point.some.injEq]
      constructor <;> simp only [X,Y,map_mul,map_pow,map_sub] <;> rfl
    · rw [hw.nonintegral x y h hi]
      exact he.nonintegral _ _ ((trace_change_iff W (v.map i) _ _).mpr h)
        (fun e => hi ((trace_change_integral_iff i v x y).mp e))

end Q484.CrystalFull
