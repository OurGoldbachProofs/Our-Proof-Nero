import Mathlib

/-! Section 4, lines 1320–1337. Descent of coefficients, rescaling a
marked point, and passage to an adapted quotient. -/
namespace Q484.Main
open MvPolynomial

variable {ι κ K : Type*} [Field K] [CharZero K]

/-- A polynomial change of coordinates with a polynomial left inverse
preserves independence in the direction needed for a chosen lift. -/
theorem recoverBySubstitution (x y : ι → K)
    (forward backward : ι → MvPolynomial ι ℚ)
    (hy : ∀ i, aeval y (forward i) = x i)
    (hinv : ∀ i, aeval backward (forward i) = X i)
    (ind : AlgebraicIndependent ℚ y) :
    AlgebraicIndependent ℚ x := by
  have eval : (aeval y : MvPolynomial ι ℚ →ₐ[ℚ] K).comp (aeval forward) = aeval x := by
    ext i
    simp [hy]
  have inv : (aeval backward).comp (aeval forward) = AlgHom.id ℚ (MvPolynomial ι ℚ) := by
    ext i : 1
    rw [AlgHom.comp_apply, aeval_X, hinv, AlgHom.id_apply]
  rw [algebraicIndependent_iff_injective_aeval, ← eval]
  intro f g h
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at h
  have eq := congrArg (aeval backward) (ind h)
  change ((aeval backward).comp (aeval forward)) f =
    ((aeval backward).comp (aeval forward)) g at eq
  simpa only [inv, AlgHom.id_apply] using eq

theorem unscale (x : ι → K) (n : ℚ) (hn : n ≠ 0)
    (ind : AlgebraicIndependent ℚ (fun i => (n : K) * x i)) :
    AlgebraicIndependent ℚ x := by
  refine recoverBySubstitution x _ (fun i => C n⁻¹ * X i)
    (fun i => C n * X i) ?_ ?_ ind
  · intro i
    have h : (n : K) ≠ 0 := by exact_mod_cast hn
    simp [h]
  · intro i
    rw [map_mul, aeval_C, aeval_X, ← mul_assoc]
    change C (n⁻¹) * C n * X i = X i
    rw [← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]

/-- The full logarithm and any projection given by a coordinate injection.
The input concerns only rational equations at the scaled logarithm. -/
theorem recoverCoordinates (F : Type*) [Field F] [CharZero F]
    [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (x : ι → K) (n : ℚ) (hn : n ≠ 0) (j : κ ↪ ι)
    (nonzero : ∀ f : MvPolynomial ι ℚ, f ≠ 0 →
      aeval (fun i => (n : K) * x i) f ≠ 0) :
    AlgebraicIndependent F x ∧ AlgebraicIndependent F (x ∘ j) ∧
      AlgebraicIndependent ℚ (x ∘ j) := by
  have h := unscale x n hn (algebraicIndependent_iff.mpr
    (fun f hf => Classical.byContradiction fun hne => nonzero f hne hf))
  have hf : AlgebraicIndependent F x := h.extendScalars F
  exact ⟨hf, hf.comp j j.injective, h.comp j j.injective⟩

end Q484.Main
