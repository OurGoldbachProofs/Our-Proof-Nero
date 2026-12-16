import Mathlib

namespace Q473Plus.Cad

theorem generic_closed_point (K A : Type) [Field K] [CharZero K]
    [CommRing A] [Nontrivial A] [Algebra K A] [Algebra.FiniteType K A] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Module.Finite K E)
      (_ : Algebra.IsSeparable K E) (q : A →ₐ[K] E), Function.Surjective q := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  letI := Ideal.Quotient.field m
  haveI := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  exact ⟨A ⧸ m, inferInstance, inferInstance, inferInstance, inferInstance,
    Ideal.Quotient.mkₐ K m, Ideal.Quotient.mk_surjective⟩

theorem generic_multisection (R K A : Type) [CommRing R] [Field K] [CharZero K]
    [Algebra R K] [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    [Nontrivial (TensorProduct R K A)] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Module.Finite K E)
      (_ : Algebra.IsSeparable K E) (q : A →+* E),
      ∀ r, q (algebraMap R A r) = algebraMap K E (algebraMap R K r) := by
  obtain ⟨E, f, a, fin, sep, q, _⟩ := generic_closed_point K (TensorProduct R K A)
  refine ⟨E,f,a,fin,sep,q.toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := R) (A := K) (B := A)).toRingHom, ?_⟩
  intro r
  change q (Algebra.TensorProduct.includeRight (algebraMap R A r)) = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R K (TensorProduct R K A),
    q.commutes]

end Q473Plus.Cad
