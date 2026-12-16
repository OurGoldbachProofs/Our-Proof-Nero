import Q484.Crystal.SliceChoice
import Q484.Crystal.SliceNormalize

namespace Q484.Crystal
open IsLocalRing WeierstrassCurve Polynomial

/-- All changes in the fibre of the identity are accounted for by the
four coordinates of v. Its last coordinate is the normalized parameter. -/
theorem slice_universal {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] (p : ℕ) [Fact p.Prime] [CharP (ResidueField A) p]
    (E : WeierstrassCurve (ResidueField A)) [E.IsElliptic] :
    ∃ (e : VariableChange (ResidueField A)) (l : Fin 5),
      (sliceLine (e • E) l).c₄^3 ≠ C (e • E).j * (sliceLine (e • E) l).Δ ∧
      ∀ W T : WeierstrassCurve A, W.map (residue A) = e • E → T.map (residue A) = e • E →
        ∃! v : Fin 5 → A, (∀ i, v i ∈ maximalIdeal A) ∧
          ∃ hu : IsUnit (1 + v 0), sliceChange v hu • W = sliceShift T l (v 4) := by
  obtain ⟨e,l,ht,hj⟩ := slice_choice p E
  refine ⟨e,l,hj,fun W T hw hT => slice_normalize W T l (hw.trans hT.symm) ?_⟩
  rw [hT]
  exact ht

theorem slice_parameter_unique {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] (T : WeierstrassCurve A) (l : Fin 5)
    (ht : ∀ w : Fin 4 → ResidueField A,
      (∀ i : Fin 5, i ≠ l → sliceTangent (T.map (residue A)) w i = 0) → w = 0)
    (z : A) (hz : z ∈ maximalIdeal A) (v : Fin 5 → A)
    (hv : ∀ i, v i ∈ maximalIdeal A) (hu : IsUnit (1 + v 0))
    (eq : sliceChange v hu • sliceShift T l z = sliceShift T l (v 4)) :
    v 4 = z := by
  have he : (sliceShift T l z).map (residue A) = T.map (residue A) := by
    have h0 : residue A z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
    ext <;> simp [sliceShift,WeierstrassCurve.map,apply_ite (residue A),h0]
  let w : Fin 5 → A := ![0,0,0,0,z]
  have hw : ∀ i, w i ∈ maximalIdeal A := by
    intro i
    fin_cases i <;> first | exact hz | exact (maximalIdeal A).zero_mem
  have hw0 : IsUnit (1 + w 0) := by change IsUnit (1 + (0 : A)); simp
  have ew : sliceChange w hw0 • sliceShift T l z = sliceShift T l (w 4) := by
    apply (sliceEquations_iff _ _ _ _ _).mp
    intro i
    fin_cases i <;> simp [sliceEquations,sliceShift,w]
  have uniq := slice_normalize _ T l he ht
  exact congrFun (uniq.unique ⟨hv,hu,eq⟩ ⟨hw,hw0,ew⟩) 4

end Q484.Crystal
