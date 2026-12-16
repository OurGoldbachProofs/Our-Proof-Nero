import Q484.Readout.FixedField

namespace Q484.Readout
open NumberField ComplexEmbedding
open scoped ComplexConjugate

variable {F : Type*} [Field F] [NumberField F]

noncomputable def halfEmbeddings (i : F) : Finset (F →+* ℂ) := by
  classical
  exact Finset.univ.filter fun σ => σ i = Complex.I

theorem mem_halfEmbeddings (i : F) (σ : F →+* ℂ) :
    σ ∈ halfEmbeddings i ↔ σ i = Complex.I := by
  classical
  simp [halfEmbeddings]

private theorem conj_twice (σ : F →+* ℂ) : conjugate (conjugate σ) = σ := by
  apply RingHom.ext; intro x
  change conj (conj (σ x)) = σ x
  simp

theorem conjugate_mem_halfEmbeddings (i : F) (hi : i ^ 2 = -1) (σ : F →+* ℂ) :
    conjugate σ ∈ halfEmbeddings i ↔ σ ∉ halfEmbeddings i := by
  simp only [mem_halfEmbeddings, ne_eq]
  change conj (σ i) = Complex.I ↔ σ i ≠ Complex.I
  have h : σ i ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, hi, map_neg, map_one, Complex.I_sq]
  have hn : -Complex.I ≠ Complex.I := by
    intro he
    have him := congrArg Complex.im he
    norm_num at him
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
  · simp [he, hn]
  · simp [he, hn]

theorem sum_halfEmbeddings {M : Type*} [AddCommMonoid M]
    (i : F) (hi : i ^ 2 = -1) (r : (F →+* ℂ) → M)
    (hr : ∀ σ, r (conjugate σ) = r σ) :
    ∑ σ, r σ = 2 • ∑ σ ∈ halfEmbeddings i, r σ := by
  classical
  have he : ∑ σ ∈ halfEmbeddings i, r σ = ∑ σ ∈ (halfEmbeddings i)ᶜ, r σ := by
    refine Finset.sum_bij (fun σ _ => conjugate σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simpa only [Finset.mem_compl, conjugate_mem_halfEmbeddings i hi, not_not] using hσ
    · intro σ _ τ _ h
      simpa only [conj_twice] using congrArg conjugate h
    · intro σ hσ
      exact ⟨conjugate σ, (conjugate_mem_halfEmbeddings i hi σ).2
        (Finset.mem_compl.mp hσ), conj_twice σ⟩
    · exact fun σ _ => (hr σ).symm
  rw [two_smul, ← Finset.sum_add_sum_compl (halfEmbeddings i) r, ← he]

theorem card_halfEmbeddings (i : F) (hi : i ^ 2 = -1) :
    Fintype.card (F →+* ℂ) = 2 * (halfEmbeddings i).card := by
  simpa [smul_eq_mul] using sum_halfEmbeddings i hi (fun _ => (1 : ℕ)) (fun _ => rfl)

end Q484.Readout

