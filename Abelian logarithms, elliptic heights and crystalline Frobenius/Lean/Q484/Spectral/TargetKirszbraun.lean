import Q484.Spectral.ImageTarget

namespace Q484.Spectral

def ImageTarget.kirszbraun (T : ImageTarget) : Prop :=
  ∀ (S : Type) [Fintype S] (x : S → ℝ × ℝ) (y : S → T.Y),
    (∀ i j, T.dist (y i) (y j) ≤ cartesianLength (x i) (x j)) →
    ∃ p : ℝ × ℝ → T.Y, p ∘ x = y ∧
      ∀ u v, T.dist (p u) (p v) ≤ cartesianLength u v

private theorem scaledLength (a : ℝ) (ha : 0 < a) (p q : ℝ × ℝ) :
    cartesianLength (a⁻¹ • p) (a⁻¹ • q) = cartesianLength p q / a := by
  change Real.sqrt ((a⁻¹ * p.1 - a⁻¹ * q.1)^2 + (a⁻¹ * p.2 - a⁻¹ * q.2)^2) = _
  simp only [← mul_sub, mul_pow, ← mul_add]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), inv_mul_eq_div]
  rfl

theorem ImageTarget.kirszbraun.extension {T : ImageTarget} (h : T.kirszbraun) :
    T.extension := by
  intro S _ x a ha y short
  obtain ⟨p,hp,hshort⟩ := h S (fun i => a⁻¹ • x i) y (fun i j => by
    rw [scaledLength a ha, le_div_iff₀ ha, mul_comm]
    exact short i j)
  refine ⟨fun u => p (a⁻¹ • u),hp,?_⟩
  intro u v
  have e := hshort (a⁻¹ • u) (a⁻¹ • v)
  rw [scaledLength a ha, le_div_iff₀ ha, mul_comm] at e
  exact e

end Q484.Spectral
