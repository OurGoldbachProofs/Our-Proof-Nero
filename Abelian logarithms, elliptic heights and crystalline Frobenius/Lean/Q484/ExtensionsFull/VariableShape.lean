import Q484.ExtensionsFull.Trace
import Q484.ExtensionsFull.Representatives
import Q484.TraceFull.RawModel

namespace Q484.ExtensionsFull
open Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.TraceFull
open scoped Classical
variable {F V L : Type} [Field F] [NumberField F]

theorem variableShape {n m N ℓ : ℕ} {cap err : ℝ}
    (places : Finset V) (samples : V → L → SliceArray n m N ℓ F)
    (reps : V → L → Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i)
    {threshold : ℝ} (ht : 0 < threshold)
    (hweight : ∀ v ∈ places, ∀ i, threshold * (Module.finrank ℚ F : ℝ) ≤
      2 * ((reps v i).card : ℝ))
    (valid : ℕ → ℕ → ℕ → ℕ → Prop)
    (localModel : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i →
      ∃ H I A ρ : ℕ, valid H I A ρ ∧
        RawModel (Fin H) (Fin I) n m N ℓ A ρ cap err ((samples v i).map σ)) :
    ∃ core rep copies rank : V → L → (F →ₐ[ℚ] ℂ) → ℕ,
      (∀ v ∈ places, ∀ i σ, represented (reps v i) σ →
        core v i (conjEmbedding σ) = core v i σ ∧ rep v i (conjEmbedding σ) = rep v i σ ∧
        copies v i (conjEmbedding σ) = copies v i σ ∧ rank v i (conjEmbedding σ) = rank v i σ) ∧
      (∀ v ∈ places, ∀ i σ, valid (core v i σ) (rep v i σ) (copies v i σ) (rank v i σ)) ∧
      ∀ v ∈ places, ∀ i σ, σ ∈ reps v i →
        RawModel (Fin (core v i σ)) (Fin (rep v i σ)) n m N ℓ
          (copies v i σ) (rank v i σ) cap err ((samples v i).map σ) := by
  have nonempty (v) (hv : v ∈ places) (i : L) : (reps v i).Nonempty := by
    have hp : 0 < threshold * (Module.finrank ℚ F : ℝ) :=
      mul_pos ht (Nat.cast_pos.mpr Module.finrank_pos)
    have hp' := hp.trans_le (hweight v hv i)
    exact Finset.card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_right hp' (by norm_num)))
  let pick := fun v i (σ : F →ₐ[ℚ] ℂ) =>
    if σ ∈ reps v i then σ else if conjEmbedding σ ∈ reps v i then conjEmbedding σ
    else if h : v ∈ places then (nonempty v h i).choose else σ
  have mem (v) (hv : v ∈ places) (i σ) : pick v i σ ∈ reps v i := by
    unfold pick
    split
    · assumption
    split
    · assumption

    exact (nonempty v hv i).choose_spec
  have stable (v) (hv : v ∈ places) (i σ) (h : represented (reps v i) σ) :
      pick v i (conjEmbedding σ) = pick v i σ := by
    rcases h with h | h
    · simp only [pick,ite_eq_right (hsep v hv i σ h),conjEmbedding_twice,ite_eq_left h]
    · have hn : σ ∉ reps v i := by
        simpa only [conjEmbedding_twice] using hsep v hv i (conjEmbedding σ) h
      simp only [pick,ite_eq_left h,ite_eq_right hn]
  have allModels (v : V) (i : L) (σ : F →ₐ[ℚ] ℂ) :
      ∃ H I A ρ : ℕ, v ∈ places → σ ∈ reps v i → valid H I A ρ ∧
        RawModel (Fin H) (Fin I) n m N ℓ A ρ cap err ((samples v i).map σ) := by
    by_cases h : v ∈ places ∧ σ ∈ reps v i
    · obtain ⟨H,I,A,ρ,hh⟩ := localModel v h.1 i σ h.2
      exact ⟨H,I,A,ρ,fun _ _ => hh⟩
    · exact ⟨0,0,0,0,fun hv hs => (h ⟨hv,hs⟩).elim⟩
  choose H I A ρ data using allModels
  refine ⟨fun v i σ => H v i (pick v i σ), fun v i σ => I v i (pick v i σ),
    fun v i σ => A v i (pick v i σ), fun v i σ => ρ v i (pick v i σ), ?_, ?_, ?_⟩
  · intro v hv i σ hs
    simp only [stable v hv i σ hs, and_self]
  · intro v hv i σ
    exact (data v i _ hv (mem v hv i σ)).1
  · intro v hv i σ hs
    have eq : pick v i σ = σ := ite_eq_left hs
    have hh := (data v i _ hv (mem v hv i σ)).2
    have transport (τ : F →ₐ[ℚ] ℂ) (e : τ = σ)
        (raw : RawModel (Fin (H v i τ)) (Fin (I v i τ)) n m N ℓ
          (A v i τ) (ρ v i τ) cap err ((samples v i).map τ)) :
        RawModel (Fin (H v i τ)) (Fin (I v i τ)) n m N ℓ
          (A v i τ) (ρ v i τ) cap err ((samples v i).map σ) := by
      subst τ
      exact raw
    exact transport _ eq hh

#print axioms variableShape
end Q484.ExtensionsFull




