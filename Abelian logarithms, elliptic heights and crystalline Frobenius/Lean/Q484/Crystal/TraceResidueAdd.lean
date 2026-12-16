import Q484.Crystal.TraceChangeResidue

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine

variable {B L k : Type*} [CommRing B] [Field L] [Field k] [DecidableEq L] [DecidableEq k]

private theorem trace_integral_chord (i : B →+* L) (E : WeierstrassCurve B)
    (x y u v m : B) (hd : IsUnit (x-u)) (hm : m * (x-u) = y-v)
    (hx : (E.map i).toAffine.Nonsingular (i x) (i y))
    (hu : (E.map i).toAffine.Nonsingular (i u) (i v)) :
    ∃ h : (E.map i).toAffine.Nonsingular (i (E.toAffine.addX x u m))
        (i (E.toAffine.addY x u y m)),
      Point.some _ _ hx + Point.some _ _ hu = Point.some _ _ h := by
  have he : i x ≠ i u := sub_ne_zero.mp (by rw [← map_sub]; exact (hd.map i).ne_zero)
  have hs : (E.map i).toAffine.slope (i x) (i u) (i y) (i v) = i m := by
    rw [slope_of_X_ne he]
    apply (div_eq_iff (sub_ne_zero.mpr he)).mpr
    rw [← map_sub,← map_sub,← map_mul,hm]
  have hn : ¬ (i x = i u ∧ i y = (E.map i).toAffine.negY (i u) (i v)) := fun h => he h.1
  have h := nonsingular_add hx hu hn
  rw [hs,map_addX,map_addY] at h
  refine ⟨h,?_⟩
  rw [Point.add_some hn,Point.some.injEq,hs,map_addX,map_addY]
  exact ⟨rfl,rfl⟩

variable (i : B →+* L) (r : B →+* k) [IsLocalHom r] (E : WeierstrassCurve B)
    (red : (E.map i).toAffine.Point → (E.map r).toAffine.Point)
    (hr : TracePointResidue i r (E.map i) (E.map r) red)

include hr in
theorem trace_residue_add (x y u v : B)
    (hx : (E.map i).toAffine.Nonsingular (i x) (i y))
    (hu : (E.map i).toAffine.Nonsingular (i u) (i v)) (hne : r x ≠ r u) :
    red (Point.some _ _ hx + Point.some _ _ hu) =
      red (Point.some _ _ hx) + red (Point.some _ _ hu) := by
  have hd : IsUnit (x-u) := isUnit_of_map_unit r _ (by
    rw [map_sub]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
  let m := (y-v) * (↑(hd.unit⁻¹) : B)
  have hm : m * (x-u) = y-v := by
    unfold m
    have hInv : (↑(hd.unit⁻¹) : B) * (x-u) = 1 :=
      (congrArg (fun z : B => (↑(hd.unit⁻¹) : B) * z) hd.unit_spec.symm).trans
        (Units.inv_mul hd.unit)
    rw [mul_assoc,hInv,mul_one]
  obtain ⟨px,ex⟩ := hr.integral x y hx
  obtain ⟨pu,eu⟩ := hr.integral u v hu
  obtain ⟨h,e⟩ := trace_integral_chord i E x y u v m hd hm hx hu
  obtain ⟨_,er⟩ := hr.integral _ _ h
  obtain ⟨_,es⟩ := trace_integral_chord r E x y u v m hd hm px pu
  rw [e,er,ex,eu,es]

include hr in
theorem trace_residue_add_of_ne (P Q : (E.map i).toAffine.Point)
    (hp : red P ≠ 0) (hq : red Q ≠ 0)
    (hne : affineCoords (E.map r).toAffine (red P) false ≠
      affineCoords (E.map r).toAffine (red Q) false) :
    red (P+Q) = red P + red Q := by
  classical
  cases P with
  | zero => exact (hp hr.origin).elim
  | some x y hx =>
    cases Q with
    | zero => exact (hq hr.origin).elim
    | some u v hu =>
      obtain ⟨a,b,rfl,rfl⟩ := not_not.mp (fun h => hp (hr.nonintegral x y hx h))
      obtain ⟨c,d,rfl,rfl⟩ := not_not.mp (fun h => hq (hr.nonintegral u v hu h))
      obtain ⟨_,ex⟩ := hr.integral a b hx
      obtain ⟨_,eu⟩ := hr.integral c d hu
      rw [ex,eu] at hne
      exact trace_residue_add i r E red hr a b c d hx hu hne

end Q484.Crystal

