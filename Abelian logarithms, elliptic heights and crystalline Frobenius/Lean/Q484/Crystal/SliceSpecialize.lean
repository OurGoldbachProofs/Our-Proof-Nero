import Q484.Crystal.SliceBaseChange

namespace Q484.Crystal
open WeierstrassCurve IsLocalRing
variable {A K : Type*} [CommRing A] [CommRing K]

theorem sliceShift_map (f : A →+* K) (T : WeierstrassCurve A) (l : Fin 5) (z : A) :
    (sliceShift T l z).map f = sliceShift (T.map f) l (f z) := by
  rw [WeierstrassCurve.ext_iff]
  simp [sliceShift, WeierstrassCurve.map, apply_ite f]

theorem slice_specialize_change (f : PowerSeries A →+* K)
    (W T : WeierstrassCurve (PowerSeries A)) (l : Fin 5)
    (v : Fin 5 → PowerSeries A) (hu : IsUnit (1 + v 0))
    (hf : f (v 4) = f PowerSeries.X)
    (eq : sliceChange v hu • W = sliceShift T l (v 4)) :
    (sliceChange v hu).map f • W.map f = sliceShift (T.map f) l (f PowerSeries.X) := by
  rw [WeierstrassCurve.map_variableChange, eq, sliceShift_map, hf]

theorem slice_specialize (f : PowerSeries A →+* K)
    (W T : WeierstrassCurve (PowerSeries A)) (l : Fin 5)
    (v : Fin 5 → PowerSeries A) (hu : IsUnit (1 + v 0))
    (hf : f (v 4) = f PowerSeries.X)
    (eq : sliceChange v hu • W = sliceShift T l (v 4)) :
    ∃ e : VariableChange K, e • W.map f = sliceShift (T.map f) l (f PowerSeries.X) :=
  ⟨_,slice_specialize_change f W T l v hu hf eq⟩

theorem sliceChange_map_residue [IsLocalRing A] [IsLocalRing K]
    (f : A →+* K) [IsLocalHom f] (v : Fin 5 → A) (hu : IsUnit (1 + v 0))
    (hv : ∀ i, v i ∈ maximalIdeal A) :
    ((sliceChange v hu).map f).map (residue K) = 1 := by
  have hz (i : Fin 5) : residue K (f (v i)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (map_nonunit f _ (hv i))
  ext <;> simp [VariableChange.map, VariableChange.one_def, sliceChange,
    Units.coe_map, IsUnit.unit_spec, hz]

theorem slice_specialize_local [IsLocalRing A] [IsLocalRing K]
    (f : PowerSeries A →+* K) [IsLocalHom f]
    (W T : WeierstrassCurve (PowerSeries A)) (l : Fin 5)
    (v : Fin 5 → PowerSeries A) (hu : IsUnit (1 + v 0))
    (hv : ∀ i, v i ∈ maximalIdeal (PowerSeries A))
    (hf : f (v 4) = f PowerSeries.X)
    (eq : sliceChange v hu • W = sliceShift T l (v 4)) :
    ∃ e : VariableChange K, e • W.map f = sliceShift (T.map f) l (f PowerSeries.X) ∧
      e.map (residue K) = 1 :=
  ⟨_,slice_specialize_change f W T l v hu hf eq,sliceChange_map_residue f v hu hv⟩

end Q484.Crystal
