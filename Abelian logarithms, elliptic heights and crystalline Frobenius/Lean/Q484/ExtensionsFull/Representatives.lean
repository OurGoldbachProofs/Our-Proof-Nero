import Q484.ExtensionsFull.Node

namespace Q484.ExtensionsFull
open Q484.Criterion Q484.Tensor Q484.Smooth Q484.Spectral Q484.Compression Module
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
  {Core Rep : Type} [Fintype Core] [DecidableEq Core] [Fintype Rep] [DecidableEq Rep]
  {H m N s copies digits width : ℕ} {entryBound budget tolerance : ℝ}

def represented (S : Finset (F →ₐ[ℚ] ℂ)) (σ : F →ₐ[ℚ] ℂ) : Prop :=
  σ ∈ S ∨ conjEmbedding σ ∈ S

theorem represented_stable (S : Finset (F →ₐ[ℚ] ℂ)) (σ : F →ₐ[ℚ] ℂ) :
    represented S σ → represented S (conjEmbedding σ) := by
  simp only [represented,conjEmbedding_twice]
  exact Or.symm

theorem represented_card (S : Finset (F →ₐ[ℚ] ℂ))
    (h : ∀ σ ∈ S, conjEmbedding σ ∉ S) :
    (Finset.univ.filter (represented S)).card = 2 * S.card := by
  have eq : Finset.univ.filter (represented S) = S ∪ S.image conjEmbedding := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, represented,
      Finset.mem_union, Finset.mem_image]
    apply or_congr_right
    constructor
    · exact fun hσ => ⟨conjEmbedding σ,hσ,conjEmbedding_twice σ⟩
    · rintro ⟨τ,hτ,rfl⟩
      simpa only [conjEmbedding_twice] using hτ
  have dis : Disjoint S (S.image conjEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro σ hσ he
    obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp he
    exact h τ hτ hσ
  rw [eq,Finset.card_union_of_disjoint dis,
    Finset.card_image_of_injective _ (conjEmbedding_involutive F).injective,two_mul]

theorem represented_register
    (S : Finset (F →ₐ[ℚ] ℂ))
    (sample : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) F)
    (h : ∀ σ ∈ S, RegisterModel Core Rep H m N s copies digits width entryBound budget
      tolerance (sample.map σ)) (σ : F →ₐ[ℚ] ℂ) (hs : represented S σ) :
    RegisterModel Core Rep H m N s copies digits width entryBound budget tolerance
      (sample.map σ) := by
  rcases hs with hs | hs
  · exact h σ hs
  · have hh := registerModel_conj (h (conjEmbedding σ) hs)
    have eq : (sample.map (conjEmbedding σ)).map (starRingEnd ℂ) = sample.map σ := by
      ext i j
      exact star_star (σ (sample i j))
    rw [eq] at hh
    exact hh

end Q484.ExtensionsFull
