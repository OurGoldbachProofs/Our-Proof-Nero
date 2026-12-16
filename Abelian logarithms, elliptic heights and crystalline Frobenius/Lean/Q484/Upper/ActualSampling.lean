import Q484.Smooth.JointPhysical

namespace Q484.Upper
open Q484.Smooth Q484.Stopping

set_option maxHeartbeats 1800000 in
theorem actualSampling {σ F Λ κ : Type} [Group F] [Group Λ]
    [Fintype σ] [DecidableEq σ] [Fintype F] [Fintype Λ] [DecidableEq F] [DecidableEq Λ]
    {n N : ℕ} [NeZero N] (full : Finset σ)
    (χ : ↥full → F → Λ →* ℂˣ) (x : ↥full → F → ℂ) (m : ℕ)
    (hm : Fintype.card F = m * Fintype.card Λ)
    (hmul : ∀ r a b g, χ r (a * b) g = χ r a g * χ r b g)
    (hsep : ∀ r, ∀ g : Λ, g ≠ 1 → ∃ i : F, χ r i g ≠ 1)
    (labels : ↥full → Finset κ) (z q : ↥full → ℂ) (t : ↥full → κ → ℂ)
    (M A B R H : ℝ) (hm' : (m : ℝ) ≤ Real.exp M) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hr : 1 + R ≤ Real.exp H) (ht : ∀ r, (labels r).card * B ≤ m * M)
    (hn : ∀ r i, ‖x r i‖ ≤ R)
    (hu : ∀ r, 2 * Real.exp (-A) ≤ ‖z r / q r‖)
    (hz : ∀ r i a, χ r i = χ r a → ∃ j : ℤ, ∃ l ∈ labels r,
      x r i - x r a = z r * ((j : ℂ) / q r + t r l))
    (hmin : ∀ r i a, χ r i = χ r a → a ≠ i → Real.exp (-B) ≤ ‖x r i - x r a‖)
    (f : ↥full → (Fin n → Fin N) → F) (hf : Function.Injective (fun i r => f r i))
    (v : ↥full → Λ → Fin n → ZMod N) (H₀ : ↥full → Fin n → ℂ)
    (hc : ∀ r i g, (χ r (f r i) g : ℂ) = Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r g p).val / N))
    (hx : ∀ r i, x r (f r i) = ∑ p, ((i p).val : ℂ) * H₀ r p) :
    let b := Real.exp (m * (2 * M + A + H)) ^ full.card
    ∃ f₁ : (Fin n → Fin N) ↪ (↥full → F),
    ∃ U : Matrix (↥full → Fin m × Λ) (↥full → F) ℂ,
    ∃ D : Matrix (↥full → F) (↥full → Fin m × Λ) ℂ,
      f₁ = jointIndex f hf ∧ D * U = 1 ∧
      (∀ y i, U y (f₁ i) = ∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
        (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
        characterJet m (∑ p, ((i p).val : ℂ) * H₀ r p) (y r).1) ∧
      (∀ y i, ‖U y i‖ ≤ b) ∧ (∀ i y, ‖D i y‖ ≤ b) ∧ U * D = 1 := by
  intro b
  obtain ⟨U,D,hdu,hud,hU,hD,hcol⟩ := jointPhysical χ x m hm hmul hsep labels z q t
    M A B R H hm' hM hA hB hR hH hr ht hn hu hz hmin f hf v H₀ hc hx
  have hb : Real.exp (m * H) ≤ Real.exp (m * (2 * M + A + H)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m))
  refine ⟨jointIndex f hf,U,D,rfl,hdu,hcol,?_,?_,hud⟩
  · intro y i
    simpa only [b, Fintype.card_coe] using
      (hU y i).trans (pow_le_pow_left₀ (Real.exp_pos _).le hb _)
  · intro i y
    simpa only [b, Fintype.card_coe] using hD i y

end Q484.Upper
