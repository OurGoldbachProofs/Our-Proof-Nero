import Q484.ExtensionsFull.Orient

namespace Q484.ExtensionsFull
open Q484.Criterion
open scoped Classical
variable {F I J : Type*} [Field F] [Algebra ℚ F]

private noncomputable def pickPlace (σ : F →ₐ[ℚ] ℂ) : F →ₐ[ℚ] ℂ :=
  Classical.choose (show ∃ τ, τ ∈ ({σ, conjEmbedding σ} : Set (F →ₐ[ℚ] ℂ)) from
    ⟨σ, Set.mem_insert _ _⟩)

private theorem pickPlace_conj (σ : F →ₐ[ℚ] ℂ) :
    pickPlace (conjEmbedding σ) = pickPlace σ := by
  have eq : ({conjEmbedding σ, conjEmbedding (conjEmbedding σ)} : Set (F →ₐ[ℚ] ℂ)) =
      {σ, conjEmbedding σ} := by
    ext τ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, conjEmbedding_twice, or_comm]
  have aux (S T : Set (F →ₐ[ℚ] ℂ)) (hs : ∃ τ, τ ∈ S) (ht : ∃ τ, τ ∈ T)
      (e : S = T) : Classical.choose hs = Classical.choose ht := by
    subst T
    rfl
  exact aux _ _ ⟨_, Set.mem_insert _ _⟩ ⟨_, Set.mem_insert _ _⟩ eq

noncomputable def orientFree (Z : (F →ₐ[ℚ] ℂ) → Matrix I J ℂ)
    (σ : F →ₐ[ℚ] ℂ) : Matrix I J ℂ :=
  if pickPlace σ = σ then Z σ else (Z (conjEmbedding σ)).map (starRingEnd ℂ)

theorem orientFree_cases (Z : (F →ₐ[ℚ] ℂ) → Matrix I J ℂ) (σ : F →ₐ[ℚ] ℂ) :
    orientFree Z σ = Z σ ∨ orientFree Z σ = (Z (conjEmbedding σ)).map (starRingEnd ℂ) := by
  unfold orientFree
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem orientFree_conj_at
    (Z : (F →ₐ[ℚ] ℂ) → Matrix I J ℂ) (σ : F →ₐ[ℚ] ℂ) (hfree : conjEmbedding σ ≠ σ) (i : I) (j : J) :
    orientFree Z (conjEmbedding σ) i j = star (orientFree Z σ i j) := by
  have h : pickPlace σ = σ ∨ pickPlace σ = conjEmbedding σ :=
    Classical.choose_spec (show ∃ τ, τ ∈ ({σ, conjEmbedding σ} : Set (F →ₐ[ℚ] ℂ)) from
      ⟨σ, Set.mem_insert _ _⟩)
  unfold orientFree
  rw [pickPlace_conj, conjEmbedding_twice]
  rcases h with h | h
  · rw [h, ite_eq_right (Ne.symm hfree), ite_eq_left rfl]
    rfl
  · rw [h, ite_eq_left rfl, ite_eq_right hfree]
    exact (star_star _).symm

theorem orientFree_conj (hfree : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (Z : (F →ₐ[ℚ] ℂ) → Matrix I J ℂ) (σ : F →ₐ[ℚ] ℂ) (i : I) (j : J) :
    orientFree Z (conjEmbedding σ) i j = star (orientFree Z σ i j) :=
  orientFree_conj_at Z σ (hfree σ) i j

end Q484.ExtensionsFull
