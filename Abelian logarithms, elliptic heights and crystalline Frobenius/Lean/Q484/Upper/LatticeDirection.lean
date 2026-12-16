import Q484.Stopping.TargetSample
import Q484.Compression.ExpandMatrix
import Q484.Compression.FullDirection

namespace Q484.Upper
open Q484.Compression Q484.Readout Q484.Stopping Q484.Main
open scoped Classical

private theorem directionBinary {n d : ℕ} (k : ℕ)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n)) (g : Fin k → Fin d) :
    let x := pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter h) g
    x = 0 ∨ x = 1 := by
  have oneLetter (j : Letter (Fin n)) :
      jetDirection (Fin n) ℂ j = 0 ∨ jetDirection (Fin n) ℂ j = 1 := by
    rcases j with (_ | _ | ⟨i,j⟩)
    · exact Or.inr rfl
    · exact Or.inl rfl
    · change (1 : Matrix (Fin n) (Fin n) ℂ) i j = 0 ∨
        (1 : Matrix (Fin n) (Fin n) ℂ) i j = 1
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  by_cases hz : ∃ i, jetDirection (Fin n) ℂ (targetLetter h (g i)) = 0
  · obtain ⟨i,hi⟩ := hz
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  · exact Or.inr (Finset.prod_eq_one fun i _ =>
      (oneLetter (targetLetter h (g i))).resolve_left (fun hi => hz ⟨i,hi⟩))

private theorem expandBinary {σ U : Type} [Fintype σ] [DecidableEq σ]
    (full : Finset σ) (H : Matrix ↥full U ℂ)
    (hb : ∀ i j, H i j = 0 ∨ H i j = 1) (c : σ) (j : ↥(fullᶜ) ⊕ U) :
    expandMatrix full H c j = 0 ∨ expandMatrix full H c j = 1 := by
  obtain ⟨x,rfl⟩ := (splitCornerEquiv full).surjective c
  rw [expandMatrix_apply]
  rcases x with i | i <;> rcases j with j | j
  · change (1 : Matrix ↥(fullᶜ) ↥(fullᶜ) ℂ) i j = 0 ∨
      (1 : Matrix ↥(fullᶜ) ↥(fullᶜ) ℂ) i j = 1
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact hb i j

theorem latticeDirection {K : Type} [Field K] {n d : ℕ}
    (β : Type) [Fintype β] [DecidableEq β] (k : ℕ)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n)) :
    ∃ w : ↥(allSelections (Fin k) (β × Fin d)) →
      ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β) → K,
    (∀ τ : K →+* ℂ, ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices (Fin k) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter h))) c j) ∧
    (∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1) := by
  let H := fullDirectionMatrix β (pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter h))
  let E := expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) H
  have hb : ∀ i j, H i j = 0 ∨ H i j = 1 := by
    intro i j
    simp only [H, fullDirectionMatrix, Matrix.of_apply]
    split
    · exact directionBinary k h _
    · exact Or.inl rfl
  refine ⟨fun i j => if E i j = 0 then 0 else 1, ?_, ?_, ?_⟩
  · intro τ i j
    change τ (if E i j = 0 then 0 else 1) = E i j
    rcases expandBinary _ H hb i j with h₀ | h₁
    · change E i j = 0 at h₀
      simp [h₀]
    · change E i j = 1 at h₁
      simp [h₁]
  · intro i j
    by_cases hij : E i j = 0 <;> simp [hij]
  · intro ψ i j
    by_cases hij : E i j = 0 <;> simp [hij]

end Q484.Upper
