import Mathlib

namespace Q484.Projection

open scoped nonZeroDivisors
attribute [local instance] FractionRing.liftAlgebra

variable (R B : Type*) [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
    [Algebra R B] [FaithfulSMul R B] [Module.Finite R B]

theorem fractionTower :
    IsScalarTower R B (FractionRing B) ∧
    IsScalarTower R (FractionRing R) (FractionRing B) ∧
    FiniteDimensional (FractionRing R) (FractionRing B) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

theorem fractionBasis :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (FractionRing R) (FractionRing B)) (v : Fin n → B),
      ∀ i, algebraMap B (FractionRing B) (v i) = b i := by
  classical
  have hs : Submodule.span (FractionRing R) (Set.range (algebraMap B (FractionRing B))) = ⊤ := by
    simpa only [Set.image_univ] using
      span_eq_top_localization_localization (FractionRing R) R⁰ (FractionRing B)
        (Submodule.span_univ (R := R) (M := B))
  obtain ⟨s, hsub, hspan, hli⟩ :=
    exists_linearIndependent (FractionRing R) (Set.range (algebraMap B (FractionRing B)))
  rw [hs] at hspan
  let b : Module.Basis s (FractionRing R) (FractionRing B) :=
    Module.Basis.mk hli (by rw [← hspan, Subtype.range_coe_subtype, Set.ofPred_mem_eq])
  let e := (Module.Finite.finite_basis b).equivFin
  choose v hv using fun x : s => hsub x.property
  refine ⟨_, b.reindex e, fun i => v (e.symm i), fun i => ?_⟩
  rw [hv, Module.Basis.reindex_apply]
  unfold b
  rw [Module.Basis.mk_apply]

end Q484.Projection
