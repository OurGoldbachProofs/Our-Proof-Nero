import Q484.PositiveSection.MovingDirection

namespace Q484.CompareFull
open Q484.Compression Q484.General Q484.PositiveSection
open scoped Classical

theorem movingHeight {α γ K : Type} [Fintype α] [Fintype γ] [DecidableEq α]
    [DecidableEq γ] [Field K] (β : Type) [Fintype β] [DecidableEq β]
    (σ₀ : K →+* ℂ) (h₀ : (α → γ) → K) (h : (α → γ) → ℂ)
    (hh : ∀ i, h i = σ₀ (h₀ i))
    {c₀ : ℕ} {b : ℝ} (hb : 1 ≤ b)
    (hd : ∀ i, (c₀:K)*h₀ i ∈ (integralClosure ℤ K).toSubring)
    (ha : ∀ ψ : K →+* ℂ, ∀ i, ‖ψ (h₀ i)‖ ≤ b) :
    let v := movingDirection β h₀
    (∀ c j, σ₀ (v c j) = (expandMatrix (fullSelectionIndices α (β × γ))
      (fullDirectionMatrix β h)) c j) ∧
    (∀ i j, (c₀:K)*v i j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ b) := by
  intro v
  refine ⟨?_,?_,?_⟩
  · intro c j
    change (v.map σ₀) c j = _
    unfold v
    rw [movingDirection_map, ← funext hh, movingDirection_complex]
  · refine movingDirectionEntry β h₀ (fun x => (c₀:K)*x ∈
      (integralClosure ℤ K).toSubring) ?_ ?_ hd
    · simp
    · rw [mul_one]
      exact (integralClosure ℤ K).natCast_mem c₀
  · intro ψ
    exact movingDirectionEntry β h₀ (fun x => ‖ψ x‖ ≤ b)
      (by simpa using zero_le_one.trans hb) (by simpa using hb) (ha ψ)

theorem movingHeightConstants {α γ K : Type} [Fintype α] [Fintype γ]
    [Field K] [NumberField K] (h₀ : (α → γ) → K) :
    ∃ c₀ : ℕ, 0 < c₀ ∧ ∃ b : ℝ, 1 ≤ b ∧
      (∀ i, (c₀:K)*h₀ i ∈ (integralClosure ℤ K).toSubring) ∧
      (∀ ψ : K →+* ℂ, ∀ i, ‖ψ (h₀ i)‖ ≤ b) := by
  obtain ⟨c,b,hc,hd,_,ha⟩ := movingDirection_bounds (fun i (_ : Unit) => h₀ i)
  exact ⟨c,hc,max 1 b,le_max_left _ _,fun i => hd i (),
    fun ψ i => (ha ψ i ()).trans (le_max_right _ _)⟩

theorem movingHeightMap {I K L : Type} [Field K] [Field L] (φ : K →+* L)
    (h₀ : I → K) {c₀ : ℕ} {b : ℝ}
    (hd : ∀ i, (c₀:K)*h₀ i ∈ (integralClosure ℤ K).toSubring)
    (ha : ∀ ψ : K →+* ℂ, ∀ i, ‖ψ (h₀ i)‖ ≤ b) :
    (∀ i, (c₀:L)*φ (h₀ i) ∈ (integralClosure ℤ L).toSubring) ∧
    (∀ ψ : L →+* ℂ, ∀ i, ‖ψ (φ (h₀ i))‖ ≤ b) := by
  refine ⟨?_,fun ψ i => ha (ψ.comp φ) i⟩
  intro i
  rw [← map_natCast φ, ← map_mul]
  exact IsIntegral.map φ.toIntAlgHom (show IsIntegral ℤ ((c₀:K)*h₀ i) from hd i)

end Q484.CompareFull


