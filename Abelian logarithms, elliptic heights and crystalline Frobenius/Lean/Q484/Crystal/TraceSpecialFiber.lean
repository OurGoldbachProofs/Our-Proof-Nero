import Q484.Crystal.TraceSliceModel

namespace Q484.Crystal
open IsLocalRing PowerSeries
variable {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]

theorem trace_curve_residue_map (f : A →+* B) [IsLocalHom f]
    (W T : WeierstrassCurve A) (h : W.map (residue A) = T.map (residue A)) :
    (W.map f).map (residue B) = (T.map f).map (residue B) := by
  have nat (U : WeierstrassCurve A) :
      (U.map (residue A)).map (ResidueField.map f) = (U.map f).map (residue B) := by
    rw [WeierstrassCurve.ext_iff]
    simp [WeierstrassCurve.map, ResidueField.map_residue]
  rw [← nat,← nat T,h]

theorem trace_special_fiber (a : PowerSeries (ResidueField A) →+* B) [IsLocalHom a]
    (W : WeierstrassCurve (PowerSeries A)) (T : WeierstrassCurve A) (l : Fin 5)
    (he : W.map (residue _) = (T.map C).map (residue _)) :
    ((W.map (PowerSeries.map (residue A))).map a).map (residue B) =
      ((sliceShift ((T.map (residue A)).map C) l X).map a).map (residue B) := by
  haveI := slice_powerSeries_residue_local (A := A)
  have eq := trace_curve_residue_map (PowerSeries.map (residue A)) _ _ he
  rw [trace_residue_constant] at eq
  apply trace_curve_residue_map a
  rw [eq,WeierstrassCurve.ext_iff]
  have hx : residue (PowerSeries (ResidueField A)) X = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro hu
    have h0 := hu.map PowerSeries.constantCoeff
    rw [constantCoeff_X] at h0
    exact not_isUnit_zero h0
  simp [sliceShift,WeierstrassCurve.map,apply_ite (residue (PowerSeries (ResidueField A))),hx]

end Q484.Crystal
