import Mathlib

namespace Q484.Projection
open Module
set_option backward.isDefEq.respectTransparency false

theorem liftFibrePoint {R S : Type} [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S))
    (p : R →+* ℂ) : ∃ q : S →+* ℂ, ∀ x : R, q (algebraMap R S x) = p x := by
  have : (RingHom.ker p).IsPrime := RingHom.ker_isPrime p
  obtain ⟨Q,hQ,hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := S) (RingHom.ker p) (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  let : Q.LiesOver (RingHom.ker p) := ⟨hc.symm⟩
  let : Algebra (R ⧸ RingHom.ker p) ℂ := (RingHom.kerLift p).toAlgebra
  let : IsTorsionFree (R ⧸ RingHom.ker p) ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (RingHom.kerLift_injective p)
  let : IsTorsionFree (R ⧸ RingHom.ker p) (S ⧸ Q) :=
    Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  let φ : (S ⧸ Q) →ₐ[R ⧸ RingHom.ker p] ℂ := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), fun x => ?_⟩
  exact φ.commutes (Ideal.Quotient.mk (RingHom.ker p) x)

end Q484.Projection
