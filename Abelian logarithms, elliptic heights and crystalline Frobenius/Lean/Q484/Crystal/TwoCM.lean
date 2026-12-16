import Mathlib

namespace Q484.Crystal

open Module Function

variable {R K L : Type*} [Ring R] [Algebra ℚ R]
    [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]

/-- Two distinct quadratic specialization fields force a scalar generic
endomorphism algebra. No commutativity of the source is required. -/
theorem twoCM_scalar (f : R →ₐ[ℚ] K) (g : R →ₐ[ℚ] L)
    (hf : Injective f) (hg : Injective g)
    (hk : finrank ℚ K = 2) (hl : finrank ℚ L = 2)
    (hne : ¬ Nonempty (K ≃ₐ[ℚ] L)) (x : R) :
    ∃ q : ℚ, x = algebraMap ℚ R q := by
  let : Nontrivial R := ⟨⟨0, 1, fun h => zero_ne_one (by
    simpa using congrArg f h : (0 : K) = 1)⟩⟩
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (by omega : 0 < finrank ℚ K)
  let : FiniteDimensional ℚ L := FiniteDimensional.of_finrank_pos (by omega : 0 < finrank ℚ L)
  let : FiniteDimensional ℚ R := FiniteDimensional.of_injective f.toLinearMap hf
  have le := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) hf
  have ne : finrank ℚ R ≠ 2 := by
    intro h
    have sf : Surjective f.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h.trans hk.symm)).mp hf
    have sg : Surjective g.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h.trans hl.symm)).mp hg
    exact hne ⟨(AlgEquiv.ofBijective f ⟨hf,sf⟩).symm.trans
      (AlgEquiv.ofBijective g ⟨hg,sg⟩)⟩
  have pos : 0 < finrank ℚ R := Module.finrank_pos
  have he : finrank ℚ ℚ = finrank ℚ R := by rw [Module.finrank_self]; omega
  have surj : Surjective (Algebra.linearMap ℚ R) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
      (algebraMap ℚ R).injective
  obtain ⟨q,hq⟩ := surj x
  exact ⟨q,hq.symm⟩

/-- An integral endomorphism in a ring embedded in its rationalization
already equals an integer multiplication. -/
theorem twoCM_integer {A : Type*} [Ring A] (j : A →+* R) (hj : Injective j)
    (f : R →ₐ[ℚ] K) (g : R →ₐ[ℚ] L)
    (hf : Injective f) (hg : Injective g)
    (hk : finrank ℚ K = 2) (hl : finrank ℚ L = 2)
    (hne : ¬ Nonempty (K ≃ₐ[ℚ] L)) (x : A) (hx : IsIntegral ℤ x) :
    ∃ n : ℤ, x = (n : A) := by
  obtain ⟨q,hq⟩ := twoCM_scalar f g hf hg hk hl hne (j x)
  have hqk : IsIntegral ℤ (algebraMap ℚ K q) := by
    rw [← f.commutes, ← hq]
    exact hx.map ((f.toRingHom.comp j).toIntAlgHom)
  have hi : IsIntegral ℤ q := by
    exact isIntegral_algebraMap_iff.mp hqk
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨n, hj ?_⟩
  rw [hq, ← hn]
  simp

end Q484.Crystal
