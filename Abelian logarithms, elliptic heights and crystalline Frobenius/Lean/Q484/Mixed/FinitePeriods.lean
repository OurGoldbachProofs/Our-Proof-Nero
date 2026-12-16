import Q484.Readout.Basis

namespace Q484.Mixed

open Q484.Readout

/-- Every torsion point has a label in the finite period grid. -/
theorem finite_period_torsion {I C : Type*} [Finite I] [AddCommGroup C]
    (expE : (I → ℂ) →+ C) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (N : ℕ) [NeZero N] : Finite {y : C // N • y = 0} := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  have labels : ∀ y : {y : C // N • y = 0},
      ∃ v : I → ZMod N, periodMap expE N ker v = y.val :=
    fun y => periodMap_surjective expE ker N onto y.val y.property
  choose label h using labels
  apply Finite.of_injective label
  intro y z hyz
  apply Subtype.ext
  exact (h y).symm.trans ((congrArg (periodMap expE N ker) hyz).trans (h z))

end Q484.Mixed
