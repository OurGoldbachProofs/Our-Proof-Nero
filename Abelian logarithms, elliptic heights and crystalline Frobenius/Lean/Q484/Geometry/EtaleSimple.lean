import Mathlib

namespace Q484.Geometry

theorem simple_field_map (K : Type) [Field K] [IsAlgClosed K]
    {S : Type} [CommRing S] [Algebra K S] [Algebra.FiniteType K S]
    (M : Type) [AddCommGroup M] [Module S M] [IsSimpleModule S M] :
    ∃ φ : S →ₐ[K] K, letI := φ.toAlgebra
      ∃ g : M →ₗ[S] K, g ≠ 0 := by
  obtain ⟨m, hm, ⟨e⟩⟩ :=
    isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule S M)
  letI : Field (S ⧸ m) := Ideal.Quotient.field m
  letI : Module.Finite K (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (S ⧸ m)
  let ψ : (S ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  let φ := ψ.comp (Ideal.Quotient.mkₐ K m)
  refine ⟨φ, ?_⟩
  letI := φ.toAlgebra
  let q : (S ⧸ m) →ₗ[S] K :=
    { toFun := ψ
      map_add' := map_add ψ
      map_smul' := by
        intro a b
        change ψ (a • b) = φ a * ψ b
        rw [Algebra.smul_def, map_mul]
        rfl }
  refine ⟨q.comp e.toLinearMap, ?_⟩
  intro he
  have h := DFunLike.congr_fun he (e.symm 1)
  change ψ (e (e.symm 1)) = 0 at h
  rw [e.apply_symm_apply, map_one] at h
  exact one_ne_zero h

end Q484.Geometry
