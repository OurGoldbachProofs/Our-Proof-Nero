import Q484.Crystal.SliceBaseChange
import Q484.Crystal.Weierstrass

namespace Q484.Crystal
open PowerSeries IsLocalRing

variable {A F K : Type*} [CommRing A] [IsLocalRing A]

theorem slice_constant_zero (s : PowerSeries A) (hs : s ∈ maximalIdeal (PowerSeries A)) :
    constantCoeff (s.map (residue A)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff]
  by_contra h
  exact hs (isUnit_iff_constantCoeff.mpr ((residue_ne_zero_iff_isUnit _).mp h))

theorem slice_fixed_obstruction [IsAdicComplete (maximalIdeal A) A]
    [IsAdicComplete (maximalIdeal (PowerSeries A)) (PowerSeries A)]
    [Field F] [NormedField K] [Algebra F K] [CompleteSpace K] [IsAlgClosed K]
    (i : A →+* F) (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hb : ∀ a, ‖algebraMap F K (i a)‖ ≤ 1)
    (hr : ∀ a, residue A a = 0 → ‖algebraMap F K (i a)‖ < 1)
    (W T : WeierstrassCurve (PowerSeries A)) (l : Fin 5)
    (he : W.map (residue _) = T.map (residue _))
    (ht : ∀ w : Fin 4 → ResidueField (PowerSeries A),
      (∀ j : Fin 5, j ≠ l → sliceTangent (T.map (residue _)) w j = 0) → w = 0)
    (obstruction : ∀ v : Fin 5 → PowerSeries (ResidueField A), (∀ j, constantCoeff (v j) = 0) →
      ∀ hu : IsUnit (1 + v 0), sliceChange v hu • W.map (PowerSeries.map (residue A)) =
        sliceShift (T.map (PowerSeries.map (residue A))) l X → False) :
    ∃ v : Fin 5 → PowerSeries A, (∀ j, v j ∈ maximalIdeal (PowerSeries A)) ∧
      (∃ hu : IsUnit (1 + v 0), sliceChange v hu • W = sliceShift T l (v 4)) ∧
      ∃ z : K, ‖z‖ < 1 ∧ HasSum (fun n : ℕ => algebraMap F K (i ((v 4).coeff n)) * z ^ n) z ∧
        IsAlgebraic F z ∧ FiniteDimensional F (IntermediateField.adjoin F ({z} : Set K)) := by
  obtain ⟨v,⟨hm,hu,eq⟩,_⟩ := slice_normalize W T l he ht
  refine ⟨v,hm,⟨hu,eq⟩,weierstrass_finite_fixed_point i ultra hb hr (v 4) ?_ ?_⟩
  · intro h
    rw [map_sub,PowerSeries.map_X,sub_eq_zero] at h
    let f := PowerSeries.map (residue A)
    have unit : IsUnit (1 + (f ∘ v) 0) := by simpa using hu.map f
    have heq : sliceChange (f ∘ v) unit • W.map f = sliceShift (T.map f) l ((f ∘ v) 4) := by
      apply (sliceEquations_iff _ _ _ _ unit).mp
      intro j
      rw [← sliceEquations_map,Function.comp_apply,(sliceEquations_iff _ _ _ _ hu).mpr eq j,map_zero]
    have hv : (f ∘ v) 4 = X := h
    rw [hv] at heq
    exact obstruction (f ∘ v) (fun j => slice_constant_zero _ (hm j)) unit heq
  · rw [map_sub,PowerSeries.map_X,coeff_zero_eq_constantCoeff,map_sub,constantCoeff_X,sub_zero]
    exact slice_constant_zero _ (hm 4)

theorem slice_fixed [IsAdicComplete (maximalIdeal A) A]
    [IsAdicComplete (maximalIdeal (PowerSeries A)) (PowerSeries A)]
    [Field F] [NormedField K] [Algebra F K] [CompleteSpace K] [IsAlgClosed K]
    (i : A →+* F) (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hb : ∀ a, ‖algebraMap F K (i a)‖ ≤ 1)
    (hr : ∀ a, residue A a = 0 → ‖algebraMap F K (i a)‖ < 1)
    (W T : WeierstrassCurve (PowerSeries A)) (l : Fin 5)
    (he : W.map (residue _) = T.map (residue _))
    (ht : ∀ w : Fin 4 → ResidueField (PowerSeries A),
      (∀ j : Fin 5, j ≠ l → sliceTangent (T.map (residue _)) w j = 0) → w = 0)
    {O S : Type*} [Ring O] [Ring S] (β : S) (sp : O → S → Prop)
    (scalar : ∀ x : O, ∃ m : ℤ, x = (m : O))
    (specialize : ∀ m : ℤ, sp (m : O) β → β = (m : S))
    (nonScalar : ∀ m : ℤ, β ≠ (m : S))
    (induce : ∀ v : Fin 5 → PowerSeries (ResidueField A), (∀ j, constantCoeff (v j) = 0) →
      ∀ hu : IsUnit (1 + v 0), sliceChange v hu • W.map (PowerSeries.map (residue A)) =
        sliceShift (T.map (PowerSeries.map (residue A))) l X → ∃ x, sp x β) :
    ∃ v : Fin 5 → PowerSeries A, (∀ j, v j ∈ maximalIdeal (PowerSeries A)) ∧
      (∃ hu : IsUnit (1 + v 0), sliceChange v hu • W = sliceShift T l (v 4)) ∧
      ∃ z : K, ‖z‖ < 1 ∧ HasSum (fun n : ℕ => algebraMap F K (i ((v 4).coeff n)) * z ^ n) z ∧
        IsAlgebraic F z ∧ FiniteDimensional F (IntermediateField.adjoin F ({z} : Set K)) := by
  refine slice_fixed_obstruction i ultra hb hr W T l he ht ?_
  intro v hv hu heq
  obtain ⟨x,hx⟩ := induce v hv hu heq
  obtain ⟨m,rfl⟩ := scalar x
  exact nonScalar m (specialize m hx)

end Q484.Crystal
