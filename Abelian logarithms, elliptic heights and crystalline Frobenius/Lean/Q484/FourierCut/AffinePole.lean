import Q484.Geometry.VectorDenominator
import Q484.FourierCut.Sublevel

namespace Q484.FourierCut
open CategoryTheory AlgebraicGeometry Metric

variable {d : ℕ} {σ : Type*} [Fintype σ] {X : Scheme} [IsAffine X]

set_option maxHeartbeats 1200000

theorem affinePoleOn_ge (h : Γ(X, ⊤)) (t : σ → Γ(X.basicOpen h, ⊤))
    (ev : (Fin d → ℂ) → Γ(X, ⊤) →+* ℂ) {S : Set (Fin d → ℂ)}
    (ha : ∀ s : Γ(X, ⊤), AnalyticOnNhd ℂ (fun y => ev y s) S)
    (f : (Fin d → ℂ) → σ → ℂ)
    (he : ∀ y ∈ S, ev y h ≠ 0 → ∃ v : Γ(X.basicOpen h, ⊤) →+* ℂ,
      (∀ s, v ((X.basicOpen h).ι.appTop s) = ev y s) ∧ ∀ i, f y i = v (t i)) :
    ∃ n : ℕ, ∀ a ≥ n, ∃ g : (Fin d → ℂ) → σ → ℂ,
      (∀ i, AnalyticOnNhd ℂ (fun y => g y i) S) ∧
      ∀ y ∈ S, ev y h ≠ 0 → ∀ i, f y i = g y i / ev y h ^ a := by
  obtain ⟨n, hn⟩ := Q484.Geometry.vectorDenominator h t
  refine ⟨n, ?_⟩
  intro a hna
  obtain ⟨u, hu⟩ := hn a hna
  refine ⟨fun y i => ev y (u i), fun i => ha (u i), ?_⟩
  intro y hy hne i
  obtain ⟨v, hv, ht⟩ := he y hy hne
  have hvu := congrArg v (hu i)
  rw [hv, map_mul, map_pow, hv] at hvu
  change f y i = ev y (u i) / ev y h ^ a
  rw [ht i, hvu, mul_div_cancel_left₀ _ (pow_ne_zero a hne)]

theorem affinePoleOn (h : Γ(X, ⊤)) (t : σ → Γ(X.basicOpen h, ⊤))
    (ev : (Fin d → ℂ) → Γ(X, ⊤) →+* ℂ) {S : Set (Fin d → ℂ)}
    (ha : ∀ s : Γ(X, ⊤), AnalyticOnNhd ℂ (fun y => ev y s) S)
    (f : (Fin d → ℂ) → σ → ℂ)
    (he : ∀ y ∈ S, ev y h ≠ 0 → ∃ v : Γ(X.basicOpen h, ⊤) →+* ℂ,
      (∀ s, v ((X.basicOpen h).ι.appTop s) = ev y s) ∧ ∀ i, f y i = v (t i)) :
    ∃ (a : ℕ) (g : (Fin d → ℂ) → σ → ℂ),
      (∀ i, AnalyticOnNhd ℂ (fun y => g y i) S) ∧
      ∀ y ∈ S, ev y h ≠ 0 → ∀ i, f y i = g y i / ev y h ^ a := by
  obtain ⟨n, hn⟩ := affinePoleOn_ge h t ev ha f he
  exact ⟨n, hn n le_rfl⟩

/-- Evaluate a regular function on the principal open, extending it by zero on the pole. -/
noncomputable def affineBasicEval (h : Γ(X, ⊤)) (t : σ → Γ(X.basicOpen h, ⊤))
    (ev : (Fin d → ℂ) → Γ(X, ⊤) →+* ℂ) (y : Fin d → ℂ) (i : σ) : ℂ := by
  classical
  exact if hn : ev y h ≠ 0 then
    (IsLocalization.Away.lift h (isUnit_iff_ne_zero.mpr hn) :
      Γ(X.basicOpen h, ⊤) →+* ℂ) (t i) else 0

theorem affinePoleGenerators {δ : ℝ} (hδ : 0 < δ)
    (h : Γ(X, ⊤)) (t : σ → Γ(X.basicOpen h, ⊤))
    (ev : (Fin d → ℂ) → Γ(X, ⊤) →+* ℂ)
    (ha : ∀ s : Γ(X, ⊤), AnalyticOnNhd ℂ (fun y => ev y s) (cthickening δ (complexCube d))) :
    ∃ (a : ℕ) (C : ℝ) (b : ℕ), 1 ≤ C ∧ C ≤ 2 ^ b ∧
      ∀ (ε η : ℝ), 0 < ε → 0 < η → η ≤ 1 →
      0 < η / (2 * C) ∧ 1 ≤ C * (η ^ a)⁻¹ ∧
      generatorBalls (affineBasicEval h t ev)
        (siteDomain ε (sublevelPole (fun y => ev y h) η)) η (η / (2 * C)) (C * (η ^ a)⁻¹) ∧
      ∀ m : ℕ, η⁻¹ ≤ 2 ^ m →
        C * (η ^ a)⁻¹ ≤ (2 : ℝ) ^ (b + m * a) ∧
        generatorBalls (affineBasicEval h t ev)
          (siteDomain ε (sublevelPole (fun y => ev y h) η)) η (η / (2 * C))
          ((2 : ℝ) ^ (b + m * a)) := by
  have he : ∀ y ∈ cthickening δ (complexCube d), ev y h ≠ 0 →
      ∃ v : Γ(X.basicOpen h, ⊤) →+* ℂ, (∀ s, v ((X.basicOpen h).ι.appTop s) = ev y s) ∧
        ∀ i, affineBasicEval h t ev y i = v (t i) := by
    intro y _ hn
    have hu := isUnit_iff_ne_zero.mpr hn
    refine ⟨IsLocalization.Away.lift h hu, fun s => ?_, fun i => ?_⟩
    · exact IsLocalization.Away.lift_eq (S := Γ(X.basicOpen h, ⊤)) h hu s
    · simp only [affineBasicEval, dite_eq_left hn]
  obtain ⟨a, g, hg, hf⟩ := affinePoleOn h t ev ha (affineBasicEval h t ev) he
  exact ⟨a, sublevel_generators hδ a _ g _ (ha h) hg hf⟩

end Q484.FourierCut
