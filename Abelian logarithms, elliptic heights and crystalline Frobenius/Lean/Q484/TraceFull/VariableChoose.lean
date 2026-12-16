import Q484.ExtensionsFull.Choose

namespace Q484.TraceFull
open Q484.Criterion Q484.Tensor Q484.Smooth Q484.Spectral Q484.Compression
open Q484.ExtensionsFull
open scoped Classical

variable {F L V : Type} [Field F] [NumberField F]
  {H m N s digits : ℕ} {entryBound budget ε : ℝ}

/-- Choose the exact model once on each representative, and extend it by
complex conjugation. Dimensions and rank bounds may vary between orbits. -/
theorem chooseVariableModels
    (places : Finset V) (sample : V → L → SliceArray H m N s F)
    (reps : V → L → Finset (F →ₐ[ℚ] ℂ))
    (iDim hDim A ρ : V → L → (F →ₐ[ℚ] ℂ) → ℕ)
    (hsep : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i)
    (hdims : ∀ v ∈ places, ∀ i σ, represented (reps v i) σ →
      iDim v i (conjEmbedding σ) = iDim v i σ ∧
      hDim v i (conjEmbedding σ) = hDim v i σ ∧
      A v i (conjEmbedding σ) = A v i σ ∧ ρ v i (conjEmbedding σ) = ρ v i σ)
    (model₀ : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i →
      RegisterModel (Fin (iDim v i σ)) (Fin (hDim v i σ)) H m N s
        (A v i σ) digits (ρ v i σ) entryBound budget ε ((sample v i).map σ)) :
    ∃ Y : V → L → (F →ₐ[ℚ] ℂ) → SliceArray H m N s ℂ,
      (∀ v ∈ places, ∀ i σ, represented (reps v i) σ → ∀ a b,
        Y v i (conjEmbedding σ) a b = star (Y v i σ a b)) ∧
      ∀ v ∈ places, ∀ i σ, represented (reps v i) σ →
        RegisterModel (Fin (iDim v i σ)) (Fin (hDim v i σ)) H m N s
          (A v i σ) digits (ρ v i σ) entryBound budget 0 (Y v i σ) ∧
        ∀ a b, ‖σ (sample v i a b) - Y v i σ a b‖ ≤ ε := by
  have one (v : V) (i : L) (σ : F →ₐ[ℚ] ℂ) : ∃ Z : SliceArray H m N s ℂ,
      v ∈ places → σ ∈ reps v i →
      RegisterModel (Fin (iDim v i σ)) (Fin (hDim v i σ)) H m N s
        (A v i σ) digits (ρ v i σ) entryBound budget 0 Z ∧
      ∀ a b, ‖σ (sample v i a b) - Z a b‖ ≤ ε := by
    by_cases h : v ∈ places ∧ σ ∈ reps v i
    · obtain ⟨b,c,r,l,y,hb,hc,he,hr,hl,hy,eq⟩ := model₀ v h.1 i σ h.2
      exact ⟨y,fun _ _ => ⟨⟨b,c,r,l,y,hb,hc,he,hr,hl,fun a j => by simp,eq⟩,hy⟩⟩
    · exact ⟨0,fun hv hs => (h ⟨hv,hs⟩).elim⟩
  choose Z hZ using one
  let Y := fun v i σ => if σ ∈ reps v i then Z v i σ
    else (Z v i (conjEmbedding σ)).map (starRingEnd ℂ)
  refine ⟨Y,?_,?_⟩
  · intro v hv i σ hσ a b
    rcases hσ with hs | hs
    · simp only [Y, if_pos hs, if_neg (hsep v hv i σ hs), conjEmbedding_twice]
      rfl
    · have hn : σ ∉ reps v i := by
        simpa only [conjEmbedding_twice] using hsep v hv i (conjEmbedding σ) hs
      simp only [Y, if_pos hs, if_neg hn]
      exact (star_star (Z v i (conjEmbedding σ) a b)).symm
  · intro v hv i σ hσ
    by_cases hs : σ ∈ reps v i
    · simp only [Y, if_pos hs]
      exact hZ v i σ hv hs
    · obtain ⟨hi,hh,ha,hρ⟩ := hdims v hv i σ hσ
      obtain ⟨hm,he⟩ := hZ v i (conjEmbedding σ) hv (hσ.resolve_left hs)
      simp only [Y, if_neg hs]
      rw [hi,hh,ha,hρ] at hm
      refine ⟨registerModel_conj hm,fun a b => ?_⟩
      change ‖σ (sample v i a b) - star (Z v i (conjEmbedding σ) a b)‖ ≤ _
      rw [← norm_star, star_sub, star_star]
      exact he a b

end Q484.TraceFull
