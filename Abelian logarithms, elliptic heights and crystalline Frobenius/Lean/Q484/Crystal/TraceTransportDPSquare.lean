import Q484.Crystal.PDSplitDerivation
import Q484.Crystal.TraceTransportDual

namespace Q484.Crystal
open TrivSqZeroExt
variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
    {J : Ideal R} {I : Ideal A}

theorem trace_transport_split_dpow (h : DividedPowers I) (x : A) (m : M) (n : ℕ) :
    (splitPD h M).dpow (n+1) ⟨x,m⟩ = ⟨h.dpow (n+1) x,h.dpow n x • m⟩ := rfl

theorem trace_transport_dp_square (g : DividedPowers J) (h : DividedPowers I)
    (base : I = J.map (algebraMap R A)) (pd : g.IsDPMorphism h (algebraMap R A))
    (d : Derivation R A M) :
    h.IsDPMorphism (splitPD h M) (splitGraph d) := by
  apply DividedPowers.IsDPMorphism.of_comp g h (splitPD h M) (algebraMap R A)
    (splitGraph d) base pd
  have eq : (splitGraph d).comp (algebraMap R A) =
      (algebraMap A (TrivSqZeroExt A M)).comp (algebraMap R A) := by
    apply RingHom.ext
    intro r
    exact TrivSqZeroExt.ext rfl (d.map_algebraMap r)
  rw [eq]
  exact DividedPowers.IsDPMorphism.comp _ (splitPD_inl h) pd

theorem trace_transport_dp_deriv (g : DividedPowers J) (h : DividedPowers I)
    (base : I = J.map (algebraMap R A)) (pd : g.IsDPMorphism h (algebraMap R A))
    (d : Derivation R A M) (x : A) (hx : x ∈ I) (n : ℕ) :
    d (h.dpow (n+1) x) = h.dpow n x • d x := by
  exact congrArg TrivSqZeroExt.snd
    ((trace_transport_dp_square g h base pd d).map_dpow (n := n+1) hx)

theorem trace_transport_dp_naturality {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : DividedPowers J) (h : DividedPowers I)
    (base : I = J.map (algebraMap R A)) (pd : g.IsDPMorphism h (algebraMap R A))
    (d : Derivation R A A) (F B C : Matrix ι ι A)
    (square : ∀ v : A →+* DualNumber A, h.IsDPMorphism (splitPD h A) v →
      (∀ a, (v a).fst = a) → (∀ a, (v a).snd = d a) →
      F.map v * traceTransportDual 1 B =
        traceTransportDual 1 C * F.map (algebraMap A (DualNumber A))) :
    F.map d = C * F - F * B := by
  exact (trace_transport_dual_map_iff F B C (splitGraph d) (fun _ => rfl)).mp
    (square _ (trace_transport_dp_square g h base pd d) (fun _ => rfl) (fun _ => rfl))

end Q484.Crystal
