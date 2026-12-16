import Mathlib

namespace Q484.Local

open NumberField Module
open scoped ComplexConjugate

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Algebra F ℂ]

/-- The fixed embedding is the given F-algebra structure on ℂ.
Its value on a square root of -1 cannot be fixed by conjugation. -/
theorem prolongations_not_conjugate (i : F) (hi : i ^ 2 = -1)
    (φ ψ : K →ₐ[F] ℂ) :
    ComplexEmbedding.conjugate φ.toRingHom ≠ ψ.toRingHom := by
  intro h
  have he := DFunLike.congr_fun h (algebraMap F K i)
  change conj (φ (algebraMap F K i)) = ψ (algebraMap F K i) at he
  rw [φ.commutes, ψ.commutes] at he
  have him := congrArg Complex.im he
  rw [Complex.conj_im] at him
  have hz : (algebraMap F ℂ i).im = 0 := by linarith
  have hs : (algebraMap F ℂ i) ^ 2 = -1 := by
    rw [← map_pow, hi, map_neg, map_one]
  have hr := congrArg Complex.re hs
  simp only [pow_two, Complex.mul_re, hz, Complex.neg_re, Complex.one_re] at hr
  nlinarith [sq_nonneg (algebraMap F ℂ i).re]

/-- Lines 1117–1119. Distinct prolongations give distinct infinite places. -/
theorem prolongation_place_injective (i : F) (hi : i ^ 2 = -1) :
    Function.Injective (fun φ : K →ₐ[F] ℂ => InfinitePlace.mk φ.toRingHom) := by
  intro φ ψ h
  rcases InfinitePlace.mk_eq_iff.mp h with he | he
  · apply AlgHom.ext
    intro x
    exact DFunLike.congr_fun he x
  · exact (prolongations_not_conjugate i hi φ ψ he).elim

variable [NumberField F]

/-- The sum is indexed by the prolongations, without repetitions by
prolongation_place_injective. Its summands are actual place multiplicities. -/
theorem prolongation_place_weight (i : F) (hi : i ^ 2 = -1) (K : Type*)
    [Field K] [NumberField K] [Algebra F K] [FiniteDimensional F K] :
    (∑ φ : K →ₐ[F] ℂ, ((InfinitePlace.mk φ.toRingHom).mult : ℝ) / finrank ℚ K) =
      (2 : ℝ) / finrank ℚ F := by
  have hm (φ : K →ₐ[F] ℂ) : (InfinitePlace.mk φ.toRingHom).mult = 2 := by
    apply InfinitePlace.IsComplex.mult_eq_two
    apply InfinitePlace.isComplex_mk_iff.mpr
    exact prolongations_not_conjugate i hi φ φ
  have hf : (finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < finrank ℚ F from Module.finrank_pos).ne'
  have hk : (finrank F K : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < finrank F K from Module.finrank_pos).ne'
  simp only [hm, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ, AlgHom.card,
    nsmul_eq_mul, ← Module.finrank_mul_finrank ℚ F K, Nat.cast_mul]
  field_simp <;> ring

end Q484.Local
