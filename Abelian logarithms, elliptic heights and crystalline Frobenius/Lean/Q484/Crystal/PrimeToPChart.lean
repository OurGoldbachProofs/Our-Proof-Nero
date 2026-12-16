import Mathlib

namespace Q484.Crystal
open Polynomial WeierstrassCurve.Affine

variable {L U : Type*} [Field L] [Field U] [Algebra L U]

theorem primeToPChartEquiv (V : WeierstrassCurve.Affine L) (u v : U)
    (hu : Transcendental L u)
    (h : v^2 + algebraMap L U V.a₁*u*v + algebraMap L U V.a₃*v =
      u^3 + algebraMap L U V.a₂*u^2 + algebraMap L U V.a₄*u + algebraMap L U V.a₆) :
    ∃ e : V.CoordinateRing ≃ₐ[L] Algebra.adjoin L ({u,v} : Set U),
      (e (AdjoinRoot.of V.polynomial X) : U) = u ∧
      (e (AdjoinRoot.root V.polynomial) : U) = v := by
  have he : V.polynomial.eval₂ (aeval (R := L) u) v = 0 := by
    simp only [WeierstrassCurve.Affine.polynomial, eval₂_sub, eval₂_add, eval₂_mul,
      eval₂_pow, eval₂_X, eval₂_C]
    change v^2 + aeval u (C V.a₁ * X + C V.a₃) * v -
      aeval u (X^3 + C V.a₂ * X^2 + C V.a₄ * X + C V.a₆) = 0
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
    linear_combination h
  let f : V.CoordinateRing →ₐ[L] U := AdjoinRoot.liftAlgHom V.polynomial (aeval u) v he
  have fp (p : L[X]) : f (algebraMap L[X] V.CoordinateRing p) = aeval u p :=
    AdjoinRoot.liftAlgHom_of _ _ _ _ _
  have fv : f (AdjoinRoot.root V.polynomial) = v := AdjoinRoot.liftAlgHom_root _ _ _ _
  have fu : f (AdjoinRoot.of V.polynomial X) = u := (fp X).trans (aeval_X u)
  have : Algebra.IsIntegral L[X] V.CoordinateRing :=
    AdjoinRoot.isIntegral_of_monic monic_polynomial
  have fi : Function.Injective f := by
    apply (RingHom.injective_iff_ker_eq_bot f).mpr
    apply Ideal.eq_bot_of_under_eq_bot (R := L[X])
    refine eq_bot_iff.mpr fun p hp => Ideal.mem_bot.mpr ?_
    change f (algebraMap L[X] V.CoordinateRing p) = 0 at hp
    rw [fp] at hp
    exact (transcendental_iff_injective.mp hu) (hp.trans (map_zero _).symm)
  have fr : f.range = Algebra.adjoin L ({u,v} : Set U) := by
    apply le_antisymm
    · have mem (p : L[X]) : aeval u p ∈ Algebra.adjoin L ({u,v} : Set U) :=
        Algebra.adjoin_mono (show ({u} : Set U) ⊆ {u,v} by simp)
          (aeval_mem_adjoin_singleton L u)
      rintro _ ⟨z,rfl⟩
      obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq z
      change f (p • (1 : V.CoordinateRing) + q • AdjoinRoot.root V.polynomial) ∈ _
      rw [Algebra.smul_def, Algebra.smul_def, map_add, map_mul, map_mul, map_one,
        mul_one, fp, fp, fv]
      exact Subalgebra.add_mem _ (mem p)
        (Subalgebra.mul_mem _ (mem q) (Algebra.subset_adjoin (by simp)))
    · apply Algebra.adjoin_le
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact ⟨_,fu⟩
      · rw [Set.mem_singleton_iff.mp hz]
        exact ⟨_,fv⟩
  exact ⟨(AlgEquiv.ofInjective f fi).trans (Subalgebra.equivOfEq _ _ fr), fu, fv⟩

end Q484.Crystal

