import Q484.Crystal.SliceFixed
import Q484.Crystal.PowerComplete
import Q484.Crystal.IntegralBall
import Q484.Crystal.FiniteSpecialization

namespace Q484.Crystal
open PowerSeries IsLocalRing WeierstrassCurve
variable {A F K : Type*} [CommRing A] [IsLocalRing A]
theorem slice_integral_obstruction [IsAdicComplete (maximalIdeal A) A]

    [NontriviallyNormedField F] [CompleteSpace F] [NormedField K] [NormedAlgebra F K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    (i : A →+* F)
    (hb : ∀ a, ‖algebraMap F K (i a)‖ ≤ 1)
    (hr : ∀ a, residue A a = 0 → ‖algebraMap F K (i a)‖ < 1)
    (W T : WeierstrassCurve (PowerSeries A)) (l : Fin 5)
    (he : W.map (residue _) = T.map (residue _))
    (ht : ∀ w : Fin 4 → ResidueField (PowerSeries A),
      (∀ j : Fin 5, j ≠ l → sliceTangent (T.map (residue _)) w j = 0) → w = 0)
    (obstruction : ∀ v : Fin 5 → PowerSeries (ResidueField A), (∀ j, constantCoeff (v j) = 0) →
      ∀ hu : IsUnit (1 + v 0), sliceChange v hu • W.map (PowerSeries.map (residue A)) =
        sliceShift (T.map (PowerSeries.map (residue A))) l X → False) :
    ∃ (L : IntermediateField F K) (B : Subring K) (_ : IsLocalRing B),
      FiniteDimensional F L ∧ (∀ x : K, x ∈ B ↔ x ∈ L ∧ ‖x‖ ≤ 1) ∧
      ∃ g : PowerSeries A →+* B, IsLocalHom g ∧ ‖(g X : K)‖ < 1 ∧
        (∀ a : A, (g (C a) : K) = algebraMap F K (i a)) ∧
        ∃ e : VariableChange B, e • W.map g = sliceShift (T.map g) l (g X) ∧
          e.map (residue B) = 1 := by
  haveI := powerSeries_complete A
  obtain ⟨v,hm,⟨hu,eq⟩,z,hz,hs,_,hd⟩ := slice_fixed_obstruction i
    IsUltrametricDist.norm_add_le_max hb hr W T l he ht obstruction
  let L := IntermediateField.adjoin F ({z} : Set K)
  have hL : z ∈ L := IntermediateField.subset_adjoin F _ (Set.mem_singleton _)
  obtain ⟨B,hB,hlocal,unit⟩ := integral_ball L
  obtain ⟨g,hg,hx,hc,e,heq,he0⟩ := finite_specialization i z hz
    IsUltrametricDist.norm_add_le_max hb hr L hL B hB unit W T l v hu hm eq hs
  exact ⟨L,B,hlocal,hd,hB,g,hg,by rwa [hx],hc,e,heq,he0⟩

theorem slice_integral [IsAdicComplete (maximalIdeal A) A]

    [NontriviallyNormedField F] [CompleteSpace F] [NormedField K] [NormedAlgebra F K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    (i : A →+* F)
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
    ∃ (L : IntermediateField F K) (B : Subring K) (_ : IsLocalRing B),
      FiniteDimensional F L ∧ (∀ x : K, x ∈ B ↔ x ∈ L ∧ ‖x‖ ≤ 1) ∧
      ∃ g : PowerSeries A →+* B, IsLocalHom g ∧ ‖(g X : K)‖ < 1 ∧
        (∀ a : A, (g (C a) : K) = algebraMap F K (i a)) ∧
        ∃ e : VariableChange B, e • W.map g = sliceShift (T.map g) l (g X) ∧
          e.map (residue B) = 1 := by
  refine slice_integral_obstruction i hb hr W T l he ht ?_
  intro v hv hu heq
  obtain ⟨x,hx⟩ := induce v hv hu heq
  obtain ⟨m,rfl⟩ := scalar x
  exact nonScalar m (specialize m hx)

end Q484.Crystal
