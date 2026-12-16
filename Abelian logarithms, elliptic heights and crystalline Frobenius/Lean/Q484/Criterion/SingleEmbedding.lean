import Q484.Criterion.FullWeight

namespace Q484.Criterion

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F]

/-- The distinguished embedding used for rounding need not lie over the
chosen embedding of L. Choose the sign of the imaginary unit at that embedding. -/
theorem singleEmbeddingChoice (imag : L) (himag : imag ^ 2 = -1)
    (σ₀ : F →ₐ[ℚ] ℂ) :
    conjEmbedding σ₀ ≠ σ₀ ∧ ∃ ii : F, σ₀ ii = Complex.I := by
  have h : (algebraMap L F imag)^2 = -1 := by
    rw [← map_pow, himag, map_neg, map_one]
  refine ⟨conjEmbedding_ne _ h σ₀, ?_⟩
  have he : σ₀ (algebraMap L F imag) ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, h, map_neg, map_one, Complex.I_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hpos | hneg
  · exact ⟨_, hpos⟩
  · exact ⟨-algebraMap L F imag, by rw [map_neg, hneg, neg_neg]⟩

theorem distinguished_not_real (σ₀ : F →ₐ[ℚ] ℂ) (ii : F)
    (hii : σ₀ ii = Complex.I) : conjEmbedding σ₀ ≠ σ₀ := by
  apply conjEmbedding_ne ii _ σ₀
  apply σ₀.injective
  change σ₀ (ii ^ 2) = σ₀ (-1)
  rw [map_pow, hii, Complex.I_sq, map_neg, map_one]

variable [Algebra L ℂ] [FiniteDimensional L F]

/-- All prolongations use a single choice of sign over the fixed field. -/
theorem fixedProlongationChoice (imag : L) (himag : imag ^ 2 = -1) :
    ∃ ii : F, ∀ φ : F →ₐ[L] ℂ, φ ii = Complex.I ∧
      conjEmbedding (φ.restrictScalars ℚ) ≠ φ.restrictScalars ℚ := by
  have he : algebraMap L ℂ imag ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, himag, map_neg, map_one, Complex.I_sq]
  obtain ⟨x, hx⟩ : ∃ x : L, algebraMap L ℂ x = Complex.I := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact ⟨imag, h⟩
    · exact ⟨-imag, by rw [map_neg, h, neg_neg]⟩
  refine ⟨algebraMap L F x, fun φ => ?_⟩
  have h := (φ.commutes x).trans hx
  exact ⟨h, distinguished_not_real (φ.restrictScalars ℚ) (algebraMap L F x) h⟩

def pairedProlongation (L : Type) [Field L] [NumberField L] [Algebra L F]
    [Algebra L ℂ] (σ : F →ₐ[ℚ] ℂ) : Prop :=
  ∃ φ : F →ₐ[L] ℂ, σ = φ.restrictScalars ℚ ∨ σ = conjEmbedding (φ.restrictScalars ℚ)

theorem pairedProlongation_good (φ : F →ₐ[L] ℂ) :
    pairedProlongation L (φ.restrictScalars ℚ) := ⟨φ, Or.inl rfl⟩

theorem pairedProlongation_conj (σ : F →ₐ[ℚ] ℂ) (h : pairedProlongation L σ) :
    pairedProlongation L (conjEmbedding σ) := by
  obtain ⟨φ, rfl | rfl⟩ := h
  · exact ⟨φ, Or.inr rfl⟩
  · rw [conjEmbedding_twice]
    exact pairedProlongation_good φ

/-- The two copies of the extension set are disjoint because L contains i. -/
theorem pairedProlongation_sum {M : Type*} [AddCommMonoid M]
    (imag : L) (himag : imag ^ 2 = -1) (f : (F →ₐ[ℚ] ℂ) → M)
    [DecidablePred (pairedProlongation (F := F) L)] :
    ∑ τ ∈ Finset.univ.filter (pairedProlongation L), f τ =
      ∑ φ : F →ₐ[L] ℂ, (f (φ.restrictScalars ℚ) +
        f (conjEmbedding (φ.restrictScalars ℚ))) := by
  classical
  let g : (F →ₐ[L] ℂ) ⊕ (F →ₐ[L] ℂ) → (F →ₐ[ℚ] ℂ) :=
    Sum.elim (fun φ => φ.restrictScalars ℚ) (fun φ => conjEmbedding (φ.restrictScalars ℚ))
  have sep (φ ψ : F →ₐ[L] ℂ) :
      conjEmbedding (φ.restrictScalars ℚ) ≠ ψ.restrictScalars ℚ := by
    intro h
    apply Q484.Local.prolongations_not_conjugate imag himag φ ψ
    exact RingHom.ext fun x => DFunLike.congr_fun h x
  have inj : Function.Injective g := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (AlgHom.ext fun x => DFunLike.congr_fun h x)
      | inr b => exact (sep b a h.symm).elim
    | inr a =>
      cases b with
      | inl b => exact (sep a b h).elim
      | inr b =>
        change conjEmbedding (a.restrictScalars ℚ) = conjEmbedding (b.restrictScalars ℚ) at h
        have he := congrArg conjEmbedding h
        rw [conjEmbedding_twice, conjEmbedding_twice] at he
        exact congrArg Sum.inr (AlgHom.ext fun x => DFunLike.congr_fun he x)
  have hset : Finset.univ.filter (pairedProlongation (F := F) L) =
      Finset.univ.image g := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨φ, rfl | rfl⟩
      · exact ⟨Sum.inl φ, rfl⟩
      · exact ⟨Sum.inr φ, rfl⟩
    · rintro ⟨φ | φ, rfl⟩
      · exact ⟨φ, Or.inl rfl⟩
      · exact ⟨φ, Or.inr rfl⟩
  rw [hset, Finset.sum_image inj.injOn, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl

theorem existsPairedEmbedding (imag : L) (himag : imag ^ 2 = -1) :
    ∃ σ₀ : F →ₐ[ℚ] ℂ, pairedProlongation L σ₀ ∧ conjEmbedding σ₀ ≠ σ₀ ∧
      ∃ ii : F, σ₀ ii = Complex.I := by
  let φ : F →ₐ[L] ℂ := IsAlgClosed.lift
  exact ⟨φ.restrictScalars ℚ, pairedProlongation_good φ,
    singleEmbeddingChoice imag himag (φ.restrictScalars ℚ)⟩

/-- Transport any conjugation-stable model predicate to the full paired set. -/
theorem pairedProlongation_transfer (model : (F →ₐ[ℚ] ℂ) → Prop)
    (onExtensions : ∀ φ : F →ₐ[L] ℂ, model (φ.restrictScalars ℚ))
    (onConj : ∀ σ, model σ → model (conjEmbedding σ))
    (σ : F →ₐ[ℚ] ℂ) (h : pairedProlongation L σ) : model σ := by
  obtain ⟨φ, rfl | rfl⟩ := h
  · exact onExtensions φ
  · exact onConj _ (onExtensions φ)

end Q484.Criterion
