import Q484.Crystal.TraceTransportFrobReduction
import Q484.Crystal.TraceTransportFrobAll
import Q484.Crystal.PDEnvelope

namespace Q484.Crystal
variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [Algebra ℤ_[p] R]

theorem trace_transport_p_ideal : Ideal.span {(p : R)} =
    (Ideal.span {(p : ℤ_[p])}).map (algebraMap ℤ_[p] R) := by
  rw [Ideal.map_span,Set.image_singleton,map_natCast]

noncomputable def traceTransportPadicPD : DividedPowers (Ideal.span {(p : R)}) :=
  Classical.choose (principalPD_exists (PadicInt.dividedPowers p) (p : ℤ_[p]) rfl
    (algebraMap ℤ_[p] R) (trace_transport_p_ideal p R))

theorem trace_transport_padic_compat :
    (PadicInt.dividedPowers p).IsDPMorphism (traceTransportPadicPD p R) (algebraMap ℤ_[p] R) :=
  Classical.choose_spec (principalPD_exists (PadicInt.dividedPowers p) (p : ℤ_[p]) rfl
    (algebraMap ℤ_[p] R) (trace_transport_p_ideal p R))

theorem trace_transport_padic_scalar (S : Type*) [CommRing S] [Algebra ℤ_[p] S]
    [Algebra R S] [IsScalarTower ℤ_[p] R S] :
    (traceTransportPadicPD p R).IsDPMorphism (traceTransportPadicPD p S) (algebraMap R S) := by
  apply DividedPowers.IsDPMorphism.of_comp (PadicInt.dividedPowers p)
    (traceTransportPadicPD p R) (traceTransportPadicPD p S)
    (algebraMap ℤ_[p] R) (algebraMap R S) (trace_transport_p_ideal p R)
    (trace_transport_padic_compat p R)
  rw [← IsScalarTower.algebraMap_eq ℤ_[p] R S]
  exact trace_transport_padic_compat p S

end Q484.Crystal
