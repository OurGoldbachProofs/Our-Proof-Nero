import Q484.Crystal.TraceTransportDPSquare
import Q484.Crystal.KahlerPrimitive

namespace Q484.Crystal
open TrivSqZeroExt KaehlerDifferential
variable {R A M L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
  {J : Ideal R} {I : Ideal A}

/-- Endpoints are indexed by a section of the square-zero extension and a lift.
Only the infinitesimal component of the integral on a vertical edge is needed. -/
theorem trace_transport_primitive_deriv (g : DividedPowers J) (h : DividedPowers I)
    (base : I = J.map (algebraMap R A)) (pd : g.IsDPMorphism h (algebraMap R A))
    (d : Derivation R A M) (integral : L → L → A) (pull : L → M)
    (path : (A →+* TrivSqZeroExt A M) → L → (A →+* TrivSqZeroExt A M) → L →
      TrivSqZeroExt A M)
    (natural : ∀ v : A →+* TrivSqZeroExt A M, h.IsDPMorphism (splitPD h M) v → (∀ x, (v x).fst = x) →
      ∀ P Q, path v P v Q = v (integral P Q))
    (vertical : ∀ P, (path (algebraMap A (TrivSqZeroExt A M)) P (splitGraph d) P).snd =
      pull P)
    (triangle : ∀ u P v Q w T, path u P w T = path u P v Q + path v Q w T)
    (P Q : L) : d (integral P Q) = pull Q - pull P := by
  let u := algebraMap A (TrivSqZeroExt A M)
  let v := splitGraph d
  have sq := (triangle u P v P v Q).symm.trans (triangle u P u Q v Q)
  rw [natural v (trace_transport_dp_square g h base pd d) (fun _ => rfl),
      natural u (splitPD_inl h) (fun _ => rfl)] at sq
  have e := congrArg TrivSqZeroExt.snd sq
  change (path u P v P).snd + d (integral P Q) = (0 : M) + (path u Q v Q).snd at e
  rw [vertical P, vertical Q, zero_add] at e
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans e)

theorem trace_transport_primitive_diff [Module Aᵐᵒᵖ Ω[A⁄R]] [IsCentralScalar A Ω[A⁄R]]
    (g : DividedPowers J) (h : DividedPowers I)
    (base : I = J.map (algebraMap R A)) (pd : g.IsDPMorphism h (algebraMap R A))
    (integral : L → L → A) (pull : L → Ω[A⁄R])
    (path : (A →+* TrivSqZeroExt A Ω[A⁄R]) → L → (A →+* TrivSqZeroExt A Ω[A⁄R]) → L →
      TrivSqZeroExt A Ω[A⁄R])
    (natural : ∀ v : A →+* TrivSqZeroExt A Ω[A⁄R], h.IsDPMorphism (splitPD h Ω[A⁄R]) v → (∀ x, (v x).fst = x) →
      ∀ P Q, path v P v Q = v (integral P Q))
    (vertical : ∀ P, (path (algebraMap A (TrivSqZeroExt A Ω[A⁄R])) P
      (splitGraph (D R A)) P).snd = pull P)
    (triangle : ∀ u P v Q w T, path u P w T = path u P v Q + path v Q w T)
    (P Q : L) : D R A (integral P Q) = pull Q - pull P :=
  trace_transport_primitive_deriv g h base pd (D R A) integral pull path
    natural vertical triangle P Q

end Q484.Crystal
