import Q484.Crystal.SliceNormalize

namespace Q484.Crystal
open IsLocalRing
variable {A B : Type*} [CommRing A] [CommRing B]

theorem sliceEquations_map (f : A →+* B) (W T : WeierstrassCurve A) (l : Fin 5)
    (v : Fin 5 → A) :
    f ∘ sliceEquations W T l v = sliceEquations (W.map f) (T.map f) l (f ∘ v) := by
  funext i
  fin_cases i <;> simp [sliceEquations, WeierstrassCurve.map, map_ofNat, apply_ite f]

variable [IsLocalRing A] [IsLocalRing B]

theorem slice_powerSeries_residue_local :
    IsLocalHom (PowerSeries.map (residue A)) :=
  PowerSeries.map.isLocalHom (residue A)

theorem slice_maximal_map (f : A →+* B) [IsLocalHom f] (v : Fin 5 → A)
    (hv : ∀ i, v i ∈ maximalIdeal A) : ∀ i, (f ∘ v) i ∈ maximalIdeal B :=
  fun i => map_nonunit f _ (hv i)

theorem slice_solution_map (f : A →+* B) [IsLocalHom f] (W T : WeierstrassCurve A)
    (l : Fin 5) (v : Fin 5 → A)
    (hv : (∀ i, v i ∈ maximalIdeal A) ∧
      ∃ hu : IsUnit (1 + v 0), sliceChange v hu • W = sliceShift T l (v 4)) :
    (∀ i, (f ∘ v) i ∈ maximalIdeal B) ∧
      ∃ hu : IsUnit (1 + (f ∘ v) 0),
        sliceChange (f ∘ v) hu • W.map f = sliceShift (T.map f) l ((f ∘ v) 4) := by
  obtain ⟨hm,hu,eq⟩ := hv
  have unit : IsUnit (1 + (f ∘ v) 0) := by simpa using hu.map f
  refine ⟨slice_maximal_map f v hm, unit, (sliceEquations_iff _ _ _ _ unit).mp ?_⟩
  intro i
  rw [← sliceEquations_map, Function.comp_apply, (sliceEquations_iff _ _ _ _ hu).mpr eq i,
    map_zero]

theorem slice_tangent_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (E : WeierstrassCurve K) (l : Fin 5)
    (ht : ∀ w : Fin 4 → K, (∀ i : Fin 5, i ≠ l → sliceTangent E w i = 0) → w = 0) :
    ∀ w : Fin 4 → L, (∀ i : Fin 5, i ≠ l → sliceTangent (E.map f) w i = 0) → w = 0 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (sliceMatrix_injective E l ht))
  have mapped := hu.map f
  rw [RingHom.map_det] at mapped
  change IsUnit ((sliceMatrix E E l).map f).det at mapped
  rw [sliceMatrix_map] at mapped
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr mapped)
  intro w hw
  let v : Fin 5 → L := ![w 0, w 1, w 2, w 3, sliceTangent (E.map f) w l]
  have first : (fun j : Fin 4 => v j.castSucc) = w := by
    funext j
    fin_cases j <;> rfl
  have last : v 4 = sliceTangent (E.map f) w l := rfl
  have zero : v = 0 := by
    apply inj
    rw [Matrix.mulVec_zero]
    funext i
    rw [sliceMatrix_mulVec_tangent, first, last, Pi.zero_apply]
    by_cases hi : i = l
    · subst i
      simp
    · simp [Ne.symm hi, hw i hi]
  rw [← first, zero]
  rfl

theorem slice_normalize_baseChange (f : A →+* B) [IsLocalHom f]
    [IsAdicComplete (maximalIdeal B) B] (W T : WeierstrassCurve A) (l : Fin 5)
    (he : W.map (residue A) = T.map (residue A))
    (ht : ∀ w : Fin 4 → ResidueField A,
      (∀ i : Fin 5, i ≠ l → sliceTangent (T.map (residue A)) w i = 0) → w = 0)
    (v : Fin 5 → A) (w : Fin 5 → B)
    (hv : (∀ i, v i ∈ maximalIdeal A) ∧
      ∃ hu : IsUnit (1 + v 0), sliceChange v hu • W = sliceShift T l (v 4))
    (hw : (∀ i, w i ∈ maximalIdeal B) ∧
      ∃ hu : IsUnit (1 + w 0), sliceChange w hu • W.map f = sliceShift (T.map f) l (w 4)) :
    f ∘ v = w := by
  have nat (U : WeierstrassCurve A) :
      (U.map (residue A)).map (ResidueField.map f) = (U.map f).map (residue B) := by
    rw [WeierstrassCurve.ext_iff]
    simp [WeierstrassCurve.map, ResidueField.map_residue]
  have hb : (W.map f).map (residue B) = (T.map f).map (residue B) := by
    rw [← nat, ← nat T, he]
  have tb := slice_tangent_map (ResidueField.map f) _ _ ht
  rw [nat] at tb
  exact (slice_normalize _ _ l hb tb).unique (slice_solution_map f W T l v hv) hw

end Q484.Crystal
