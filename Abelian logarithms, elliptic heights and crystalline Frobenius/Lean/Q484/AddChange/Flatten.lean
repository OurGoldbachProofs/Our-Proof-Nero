import Mathlib

open MvPolynomial
namespace Q484.AddChange

/-- A single polynomial over the ground field represents the evaluation
    at every extension point, using the same generators for all coefficients. -/
theorem flatten {K B I J : Type} [Field K] [CommRing B] [Algebra K B]
    (x : I → B) (hx : Function.Surjective (MvPolynomial.aeval (R := K) x))
    (P : MvPolynomial J B) :
    ∃ Q : MvPolynomial (I ⊕ J) K,
      ∀ {L : Type} [Field L] [Algebra K L] (φ : B →ₐ[K] L) (z : J → L),
        aeval (Sum.elim (φ ∘ x) z) Q = eval₂ φ.toRingHom z P := by
  induction P using MvPolynomial.induction_on with
  | C b =>
    obtain ⟨p, hp⟩ := hx b
    refine ⟨rename Sum.inl p, ?_⟩
    intro L _ _ φ z
    have he : aeval (R := K) (Sum.elim (φ ∘ x) z ∘ Sum.inl) =
        φ.comp (aeval x) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X, AlgHom.comp_apply, aeval_X]
      rfl
    rw [aeval_rename, he, AlgHom.comp_apply, hp, eval₂_C] <;> rfl
  | add p q hp hq =>
    obtain ⟨f, hf⟩ := hp
    obtain ⟨g, hg⟩ := hq
    refine ⟨f + g, ?_⟩
    intro L _ _ φ z
    rw [map_add, hf φ z, hg φ z, eval₂_add]
  | mul_X p j hp =>
    obtain ⟨f, hf⟩ := hp
    refine ⟨f * X (Sum.inr j), ?_⟩
    intro L _ _ φ z
    rw [map_mul, hf φ z, aeval_X, eval₂_mul, eval₂_X] <;> rfl

end Q484.AddChange
