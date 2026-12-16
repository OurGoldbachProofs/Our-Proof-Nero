import Q484.AddChange.LayerIdeal
import Q484.AddChange.LayerArch
import Q484.AddChange.ProductIdeal
import Q484.AddChange.ProductArch

namespace Q484.AddChange
open Q484.Mixed Q484.Readout Q484.Smooth NumberField

/-- The order allocation is summed before taking any common denominator.
In particular the exponent of the factorial is independent of D. -/
theorem layerProduct {L X : Type} [Field L] [NumberField L] {n : ℕ}
    (B : X → (Fin n → ℕ) → L) (I J : Ideal (𝓞 L)) (ψ : L →+* ℂ)
    {H G : ℝ} (hH : 0 ≤ H) (hG : 0 ≤ G)
    (D A N : ℕ) (hN : 0 < N)
    (hf : ∀ x h, h ≤ A → ∀ k : Fin n → ℕ, (∑ i, k i) ≤ h →
      IdealClears (I * J ^ h * factorialIdeal h) (B x k))
    (ha : ∀ x h, h ≤ A → ∀ k : Fin n → ℕ, (∑ i, k i) ≤ h →
      ‖ψ (B x k)‖ ≤ Real.exp (H + h * G))
    (s : Finset X) (j k : X → ℕ) (e : X → Fin n →₀ ℕ)
    (hj : ∀ x ∈ s, j x ≤ N) (hd : s.card ≤ D) (hk : (∑ x ∈ s, k x) ≤ A) :
    let f := fun x => (layerPolynomial (B x) ((j x : L) / N) (k x)).coeff (e x)
    IdealClears (I ^ D * (J * Ideal.span {(N : 𝓞 L)}) ^ A * factorialIdeal A)
      (∏ x ∈ s, f x) ∧ ‖ψ (∏ x ∈ s, f x)‖ ≤ Real.exp (D * H + A * G) := by
  intro f
  have horder (x : X) (hx : x ∈ s) : k x ≤ A :=
    (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) hx).trans hk
  constructor
  · refine product_ideal I _ s f k ?_ D A hd hk
    intro x hx
    rw [mul_pow, ← mul_assoc, mul_right_comm _ _ (factorialIdeal (k x))]
    exact layerIdeal (B x) _ (k x) N hN (hf x _ (horder x hx)) (j x) (k x) (e x) le_rfl
  · refine productArch ψ hH hG s f k ?_ D A hd hk
    intro x hx
    exact layerArch (B x) ψ _ (k x) N hN (ha x _ (horder x hx)) (j x) (k x)
      (e x) (hj x hx) le_rfl

end Q484.AddChange
