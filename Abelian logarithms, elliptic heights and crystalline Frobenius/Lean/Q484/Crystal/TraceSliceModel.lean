import Q484.Crystal.SliceInjective
import Q484.Crystal.SliceResidue
import Q484.Crystal.SliceSpecialize

namespace Q484.Crystal
open WeierstrassCurve PowerSeries IsLocalRing

variable {A B L : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [Field L]

theorem trace_residue_constant (T : WeierstrassCurve A) :
    (T.map PowerSeries.C).map (PowerSeries.map (residue A)) =
    (T.map (residue A)).map PowerSeries.C := by
  rw [WeierstrassCurve.ext_iff]
  simp [WeierstrassCurve.map,PowerSeries.map_C]

theorem trace_slice_model {k : Type*} [Field k] [Algebra k L]
    (D : WeierstrassCurve k) (l : Fin 5)
    (f : PowerSeries k →ₐ[k] L) (hf : Function.Injective f) :
    ∃ g : Polynomial k →ₐ[k] L, Function.Injective g ∧ g Polynomial.X = f PowerSeries.X ∧
      (sliceShift (D.map PowerSeries.C) l PowerSeries.X).map f.toRingHom =
        (sliceLine D l).map g.toRingHom := by
  refine ⟨slicePolynomialMap f,slicePolynomialMap_injective f hf,?_,?_⟩
  · change f ((Polynomial.X : Polynomial k) : PowerSeries k) = _
    rw [Polynomial.coe_X]
  have e : sliceShift (D.map PowerSeries.C) l PowerSeries.X =
      (sliceLine D l).map Polynomial.coeToPowerSeries.ringHom := by
    rw [WeierstrassCurve.ext_iff]
    simp [WeierstrassCurve.map,sliceLine,sliceShift,
      Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> split <;> simp [Polynomial.coe_X]
  rw [e]
  rfl

end Q484.Crystal
