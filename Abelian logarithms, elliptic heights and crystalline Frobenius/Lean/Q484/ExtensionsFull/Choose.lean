import Q484.ExtensionsFull.Trace
import Q484.ExtensionsFull.Representatives
import Q484.ExtensionsFull.Order

namespace Q484.ExtensionsFull
open Q484.Criterion Q484.Tensor Q484.Smooth Q484.Spectral Q484.Compression
open scoped Classical
variable {F L Core Rep V : Type} [Field F] [NumberField F]
  [Fintype Core] [DecidableEq Core] [Fintype Rep] [DecidableEq Rep]
  {H m N s copies digits width : ℕ} {entryBound budget ε : ℝ}

theorem choose_models
    (places : Finset V) (sample : V → L → SliceArray H m N s F)
    (reps : V → L → Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i)
    (model₀ : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i →
      RegisterModel Core Rep H m N s copies digits width entryBound budget ε
        ((sample v i).map σ)) :
    ∃ Y : V → L → (F →ₐ[ℚ] ℂ) → SliceArray H m N s ℂ,
      (∀ v ∈ places, ∀ i σ, represented (reps v i) σ → ∀ a b, Y v i (conjEmbedding σ) a b = star (Y v i σ a b)) ∧
      ∀ v ∈ places, ∀ i σ, represented (reps v i) σ →
        RegisterModel Core Rep H m N s copies digits width entryBound budget 0 (Y v i σ) ∧
        ∀ a b, ‖σ (sample v i a b) - Y v i σ a b‖ ≤ ε := by
  let good := fun v i => represented (reps v i)
  have hconj (v : V) (_ : v ∈ places) (i : L) := represented_stable (reps v i)
  have model (v : V) (hv : v ∈ places) (i : L) :=
    represented_register (reps v i) (sample v i) (model₀ v hv i)
  let Keys := V × L × (F →ₐ[ℚ] ℂ)
  obtain ⟨Z,hZ⟩ := select_exact (fun z : Keys => z.1 ∈ places ∧ good z.1 z.2.1 z.2.2)
    (fun z => (sample z.1 z.2.1).map z.2.2) _
    (fun z hz => model z.1 hz.1 z.2.1 z.2.2 hz.2)
  let Y := fun v i => orientFree (fun σ => Z (v,i,σ))
  have hY (v) (hv : v ∈ places) (i σ) (hσ : good v i σ) :
      RegisterModel Core Rep H m N s copies digits width entryBound budget 0 (Y v i σ) ∧
      ∀ a b, ‖σ (sample v i a b) - Y v i σ a b‖ ≤ ε := by
    unfold Y
    rcases orientFree_cases (fun τ => Z (v,i,τ)) σ with eq | eq
    · rw [eq]
      exact hZ (v,i,σ) ⟨hv,hσ⟩
    · rw [eq]
      obtain ⟨h₁,h₂⟩ := hZ (v,i,conjEmbedding σ) ⟨hv,hconj v hv i σ hσ⟩
      refine ⟨registerModel_conj h₁,fun a b => ?_⟩
      have hh := h₂ a b
      change ‖star (σ (sample v i a b)) - Z (v,i,conjEmbedding σ) a b‖ ≤ _ at hh
      change ‖σ (sample v i a b) - star (Z (v,i,conjEmbedding σ) a b)‖ ≤ _
      rw [← norm_star, star_sub, star_star]
      exact hh
  refine ⟨Y,?_,hY⟩
  intro v hv i σ hσ
  apply orientFree_conj_at (fun τ => Z (v,i,τ)) σ
  intro eq
  have hs : σ ∈ reps v i := hσ.elim id (fun h => eq ▸ h)
  exact hsep v hv i σ hs (eq.symm ▸ hs)

end Q484.ExtensionsFull
