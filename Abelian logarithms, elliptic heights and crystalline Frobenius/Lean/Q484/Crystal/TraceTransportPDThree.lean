import Q484.Crystal.PDEnvelope
import Q484.Crystal.TraceTransportPDTower

namespace Q484.Crystal

theorem trace_transport_pd_three {R : Type*} [CommRing R] {D₀ : Ideal R}
    (g : DividedPowers D₀) (m : R) (hm : D₀ = Ideal.span {m})
    (U V S : Type*) [CommRing U] [CommRing V] [CommRing S]
    [Algebra R U] [Algebra R V] [Algebra R S] [Algebra U S] [Algebra V S]
    [IsScalarTower R U S] [IsScalarTower R V S] :
    ∃ (h : DividedPowers (D₀.map (algebraMap R U)))
      (k : DividedPowers (D₀.map (algebraMap R V)))
      (d : DividedPowers (D₀.map (algebraMap R S))),
      g.IsDPMorphism h (algebraMap R U) ∧ g.IsDPMorphism k (algebraMap R V) ∧
      g.IsDPMorphism d (algebraMap R S) ∧ h.IsDPMorphism d (algebraMap U S) ∧
      k.IsDPMorphism d (algebraMap V S) := by
  obtain ⟨h,pu⟩ := principalPD_exists g m hm (algebraMap R U) rfl
  obtain ⟨k,pv⟩ := principalPD_exists g m hm (algebraMap R V) rfl
  obtain ⟨d,ps⟩ := principalPD_exists g m hm (algebraMap R S) rfl
  exact ⟨h,k,d,pu,pv,ps,trace_transport_pd_tower g h d rfl pu ps,
    trace_transport_pd_tower g k d rfl pv ps⟩

end Q484.Crystal
