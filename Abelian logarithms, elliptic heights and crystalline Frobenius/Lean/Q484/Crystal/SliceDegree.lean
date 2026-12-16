import Q484.Crystal.SliceIntegral
import Q484.Crystal.SliceResidue

namespace Q484.Crystal
open PowerSeries IsLocalRing WeierstrassCurve

theorem degree_obstruction {L O : Type*} [Field L] [Ring O]
    (E W : WeierstrassCurve L)
    (Hom : WeierstrassCurve L → Type*) (deg : ∀ T, Hom T → ℤ)
    (post : ∀ T (e : VariableChange L), Hom T → Hom (e • T))
    (iso_degree : ∀ T e q, deg (e • T) (post T e q) = deg T q)
    (act : O → Hom E) (full : Function.Surjective act)
    (scalar : ∀ x : O, ∃ m : ℤ, x = (m : O))
    (square : ∀ m : ℤ, deg E (act (m : O)) = m ^ 2)
    (q : Hom W) (nonsquare : ∀ m : ℤ, m ^ 2 ≠ deg W q)
    (e : VariableChange L) (he : e • W = E) : False := by
  have h : ∃ a : Hom E, deg E a = deg W q := by
    rw [← he]
    exact ⟨post W e q,iso_degree W e q⟩
  obtain ⟨a,ha⟩ := h
  obtain ⟨x,rfl⟩ := full a
  obtain ⟨m,rfl⟩ := scalar x
  exact nonsquare m ((square m).symm.trans ha)

theorem slice_degree {A F K L O : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] [Field L] [Ring O]
    [NontriviallyNormedField F] [CompleteSpace F] [NormedField K] [NormedAlgebra F K]
    [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    (i : A →+* F) (hb : ∀ a, ‖algebraMap F K (i a)‖ ≤ 1)
    (hr : ∀ a, residue A a = 0 → ‖algebraMap F K (i a)‖ < 1)
    (W : WeierstrassCurve (PowerSeries A)) (T : WeierstrassCurve A) (l : Fin 5)
    (he : W.map (residue _) = (T.map C).map (residue _))
    (ht : ∀ w : Fin 4 → ResidueField A,
      (∀ j : Fin 5, j ≠ l → sliceTangent (T.map (residue A)) w j = 0) → w = 0)
    (f : PowerSeries (ResidueField A) →+* L)
    (E : WeierstrassCurve L)
    (hE : ((sliceLine (T.map (residue A)) l).map Polynomial.coeToPowerSeries.ringHom).map f = E)
    (Hom : WeierstrassCurve L → Type*) (deg : ∀ U, Hom U → ℤ)
    (post : ∀ U (e : VariableChange L), Hom U → Hom (e • U))
    (iso_degree : ∀ U e q, deg (e • U) (post U e q) = deg U q)
    (act : O → Hom E) (full : Function.Surjective act)
    (scalar : ∀ x : O, ∃ m : ℤ, x = (m : O))
    (square : ∀ m : ℤ, deg E (act (m : O)) = m ^ 2)
    (q : Hom ((W.map (PowerSeries.map (residue A))).map f))
    (nonsquare : ∀ m : ℤ, m ^ 2 ≠ deg _ q) :
    ∃ (M : IntermediateField F K) (B : Subring K) (_ : IsLocalRing B),
      FiniteDimensional F M ∧ (∀ x : K, x ∈ B ↔ x ∈ M ∧ ‖x‖ ≤ 1) ∧
      ∃ g : PowerSeries A →+* B, IsLocalHom g ∧ ‖(g X : K)‖ < 1 ∧
        (∀ a : A, (g (C a) : K) = algebraMap F K (i a)) ∧
        ∃ e : VariableChange B, e • W.map g = sliceShift ((T.map C).map g) l (g X) ∧
          e.map (residue B) = 1 := by
  refine slice_integral_obstruction i hb hr W (T.map C) l he (slice_tangent_residue T l ht) ?_
  intro v _ hu eq
  apply degree_obstruction E _ Hom deg post iso_degree act full scalar square q nonsquare
    ((sliceChange v hu).map f)
  rw [WeierstrassCurve.map_variableChange,eq]
  rw [← slice_shift_residue] at hE
  rw [sliceShift_map,PowerSeries.map_X] at hE
  exact hE

end Q484.Crystal
