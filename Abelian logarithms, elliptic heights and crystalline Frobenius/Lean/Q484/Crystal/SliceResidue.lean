import Q484.Crystal.SliceBaseChange
import Q484.Crystal.SliceLine

namespace Q484.Crystal
open IsLocalRing
variable {A : Type*} [CommRing A] [IsLocalRing A]

theorem slice_C_local (A : Type*) [CommRing A] :
    IsLocalHom (PowerSeries.C : A →+* PowerSeries A) := by
  constructor
  intro a h
  simpa using h.map PowerSeries.constantCoeff

set_option maxHeartbeats 800000 in
theorem slice_tangent_residue (W : WeierstrassCurve A) (l : Fin 5)
    (ht : ∀ w : Fin 4 → ResidueField A,
      (∀ i : Fin 5, i ≠ l → sliceTangent (W.map (residue A)) w i = 0) → w = 0) :
    ∀ w : Fin 4 → ResidueField (PowerSeries A),
      (∀ i : Fin 5, i ≠ l →
        sliceTangent ((W.map PowerSeries.C).map (residue (PowerSeries A))) w i = 0) →
      w = 0 := by
  have := slice_C_local A
  have e : (W.map (residue A)).map (ResidueField.map PowerSeries.C) =
      (W.map PowerSeries.C).map (residue (PowerSeries A)) := by
    rw [WeierstrassCurve.ext_iff]
    simp [WeierstrassCurve.map, ResidueField.map_residue]
  have t := slice_tangent_map (ResidueField.map (PowerSeries.C : A →+* PowerSeries A))
    (W.map (residue A)) l ht
  rw [e] at t
  exact t

theorem slice_shift_residue (W : WeierstrassCurve A) (l : Fin 5) :
    (sliceShift (W.map PowerSeries.C) l PowerSeries.X).map (PowerSeries.map (residue A)) =
      (sliceLine (W.map (residue A)) l).map Polynomial.coeToPowerSeries.ringHom := by
  rw [WeierstrassCurve.ext_iff]
  simp [WeierstrassCurve.map, sliceLine, sliceShift, apply_ite (PowerSeries.map (residue A)),
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
    PowerSeries.map_C, PowerSeries.map_X]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> split <;> simp [Polynomial.coe_X]

end Q484.Crystal
