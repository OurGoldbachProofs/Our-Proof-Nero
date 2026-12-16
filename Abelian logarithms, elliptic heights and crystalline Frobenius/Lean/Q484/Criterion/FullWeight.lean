import Q484.Criterion.ConjugatePlaces
import Q484.Local.EmbeddingWeight

namespace Q484.Criterion

open Module NumberField

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [FiniteDimensional F K] [Algebra F ℂ]

/-- Count both embeddings above each fixed complex place. -/
theorem full_embedding_weight (i : F) (hi : i ^ 2 = -1)
    (good : (K →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (hgood : ∀ φ : K →ₐ[F] ℂ, good (φ.restrictScalars ℚ))
    (hconj : ∀ σ, good σ → good (conjEmbedding σ)) :
    2 * (finrank ℚ K : ℝ) ≤
      (∑ _ ∈ Finset.univ.filter good, (1 : ℝ)) * finrank ℚ F := by
  classical
  let f : (K →ₐ[F] ℂ) ⊕ (K →ₐ[F] ℂ) → ↥(Finset.univ.filter good) :=
    Sum.elim (fun φ => ⟨φ.restrictScalars ℚ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood φ⟩⟩)
      (fun φ => ⟨conjEmbedding (φ.restrictScalars ℚ),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconj _ (hgood φ)⟩⟩)
  have sep (φ ψ : K →ₐ[F] ℂ) :
      conjEmbedding (φ.restrictScalars ℚ) ≠ ψ.restrictScalars ℚ := by
    intro h
    apply Q484.Local.prolongations_not_conjugate i hi φ ψ
    exact RingHom.ext fun x => DFunLike.congr_fun h x
  have inj : Function.Injective f := by
    intro a b h
    have e := congrArg Subtype.val h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (AlgHom.ext fun x => DFunLike.congr_fun e x)
      | inr b => exact (sep b a e.symm).elim
    | inr a =>
      cases b with
      | inl b => exact (sep a b e).elim
      | inr b =>
        change conjEmbedding (a.restrictScalars ℚ) = conjEmbedding (b.restrictScalars ℚ) at e
        have h' := congrArg conjEmbedding e
        rw [conjEmbedding_twice, conjEmbedding_twice] at h'
        exact congrArg Sum.inr (AlgHom.ext fun x => DFunLike.congr_fun h' x)
  have hc := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_sum, AlgHom.card, Fintype.card_coe] at hc
  have hr : 2 * (finrank F K : ℝ) ≤ (Finset.univ.filter good).card := by
    rw [two_mul]
    exact_mod_cast hc
  rw [← finrank_mul_finrank ℚ F K, Nat.cast_mul]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  convert mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) (finrank ℚ F)) using 1
  ring

end Q484.Criterion
