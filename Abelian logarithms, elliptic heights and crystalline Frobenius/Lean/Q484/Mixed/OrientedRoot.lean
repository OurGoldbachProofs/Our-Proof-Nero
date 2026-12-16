import Mathlib

namespace Q484.Mixed

theorem oriented_root {K : Type*} [Field K] (σ : K →+* ℂ)
    (h : ∃ i : K, i ^ 2 = -1) :
    ∃ i : K, i ^ 2 = -1 ∧ σ i = Complex.I := by
  obtain ⟨i,hi⟩ := h
  have he : σ i ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, hi, map_neg, map_one, Complex.I_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact ⟨i,hi,h⟩
  · exact ⟨-i,by rw [neg_sq,hi],by rw [map_neg,h,neg_neg]⟩

theorem node_embedding {K F : Type*} [Field K] [Field F] [CharZero F]
    [Algebra K F] (τ : F →ₐ[ℚ] ℂ) (h : ∃ i : K, i ^ 2 = -1) :
    ∃ i : K, τ (algebraMap K F i) = Complex.I := by
  obtain ⟨i,_,hi⟩ := oriented_root (τ.toRingHom.comp (algebraMap K F)) h
  exact ⟨i,hi⟩

theorem node_embedding_tower {K L : Type} [Field K] [Field L] [NumberField K]
    [CharZero L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (h : ∃ i : K, i ^ 2 = -1) :
    ∃ i : K, i ^ 2 = -1 ∧ ∀ F : IntermediateField K L,
      ∃ τ : F →ₐ[ℚ] ℂ, (∀ x : F, τ x = algebraMap L ℂ (x : L)) ∧
        τ (algebraMap K F i) = Complex.I := by
  obtain ⟨i,hi,he⟩ := oriented_root (algebraMap K ℂ) h
  refine ⟨i,hi,fun F => ⟨((algebraMap L ℂ).comp F.val.toRingHom).toRatAlgHom,
    fun _ => rfl,?_⟩⟩
  change algebraMap L ℂ (algebraMap K L i) = Complex.I
  rw [← IsScalarTower.algebraMap_apply K L ℂ, he]

end Q484.Mixed
