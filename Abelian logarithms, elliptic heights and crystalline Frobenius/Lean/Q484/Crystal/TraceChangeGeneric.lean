import Q484.Crystal.SliceSpecialize
import Q484.Crystal.SliceLine

namespace Q484.Crystal
open WeierstrassCurve PowerSeries

variable {k B L R : Type*} [Field k] [CommRing B] [Field L] [Field R] [Algebra k L]

theorem trace_change_origin (a : PowerSeries k →+* B) (r : B →+* R)
    (hr : ∀ z, constantCoeff z = 0 → r (a z) = 0)
    (v : Fin 5 → PowerSeries k) (hv : ∀ i, constantCoeff (v i) = 0)
    (hu : IsUnit (1 + v 0)) :
    ((sliceChange v hu).map a).map r = 1 := by
  have hz (j : Fin 5) := hr _ (hv j)
  ext <;> simp [VariableChange.map, VariableChange.one_def, sliceChange,
    Units.coe_map, IsUnit.unit_spec, hz]

theorem trace_change_generic (a : PowerSeries k →+* B) (i : B →+* L)
    (ac : ∀ x : k, i (a (PowerSeries.C x)) = algebraMap k L x)
    (g : Polynomial k →ₐ[k] L) (gx : g Polynomial.X = i (a PowerSeries.X))
    (W : WeierstrassCurve (PowerSeries k)) (D : WeierstrassCurve k) (l : Fin 5)
    (v : Fin 5 → PowerSeries k) (hu : IsUnit (1 + v 0))
    (e : sliceChange v hu • W = sliceShift (D.map PowerSeries.C) l PowerSeries.X) :
    ((sliceChange v hu).map a).map i • (W.map a).map i =
      (sliceLine D l).map g.toRingHom := by
  rw [WeierstrassCurve.map_variableChange,WeierstrassCurve.map_variableChange,e,
    sliceShift_map,sliceShift_map]
  have hc (x : k) : g (Polynomial.C x) = algebraMap k L x := g.commutes x
  rw [WeierstrassCurve.ext_iff]
  simp [sliceLine, sliceShift, WeierstrassCurve.map, ac, hc, gx, apply_ite g]

end Q484.Crystal
