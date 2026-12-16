import Q484.ExtensionsFull.Representatives

namespace Q484.TraceComplex
open Q484.ExtensionsFull Q484.Criterion
open scoped Classical

/-- Actual models and dimensions are only chosen on the representatives.
The conjugate uses the same dimensions. Outside the chosen orbits one
may reuse any permissible dimension, without choosing a model. -/
theorem extendOrbit {F : Type} [Field F] [NumberField F] {S : Type}
    (reps : Finset (F →ₐ[ℚ] ℂ)) (hne : reps.Nonempty)
    (sep : ∀ σ ∈ reps, conjEmbedding σ ∉ reps)
    (shape : S → Prop) (model : (F →ₐ[ℚ] ℂ) → S → Prop)
    (selected : ∀ σ ∈ reps, ∃ s, shape s ∧ model σ s) :
    ∃ dims : (F →ₐ[ℚ] ℂ) → S, (∀ σ, represented reps σ →
      dims (conjEmbedding σ) = dims σ) ∧ (∀ σ, shape (dims σ)) ∧
      ∀ σ ∈ reps, model σ (dims σ) := by
  obtain ⟨τ,hτ⟩ := hne
  choose d hd hm using selected
  let dims := fun σ : F →ₐ[ℚ] ℂ =>
    if h : σ ∈ reps then d σ h else
    if g : conjEmbedding σ ∈ reps then d (conjEmbedding σ) g else d τ hτ
  refine ⟨dims, ?_, ?_, ?_⟩
  · have eq (σ) (h : σ ∈ reps) : dims (conjEmbedding σ) = dims σ := by
      simp [dims, sep σ h, conjEmbedding_twice, h]
    rintro σ (h|h)
    · exact eq σ h
    · simpa only [conjEmbedding_twice] using (eq _ h).symm
  · intro σ
    unfold dims
    split
    · exact hd _ _
    · split <;> exact hd _ _
  · intro σ h
    simpa [dims,h] using hm σ h

end Q484.TraceComplex
