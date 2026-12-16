import Q484.Smooth.JetSampling

namespace Q484.Smooth

open Q484.Stopping

set_option maxHeartbeats 1200000 in
theorem jointPhysical {J F G κ : Type*} [Group F] [Group G]
    [Fintype J] [DecidableEq J] [Fintype F] [Fintype G] [DecidableEq F] [DecidableEq G]
    {n N : ℕ} [NeZero N] (χ : J → F → G →* ℂˣ) (x : J → F → ℂ) (m : ℕ)
    (hm : Fintype.card F = m * Fintype.card G)
    (hmul : ∀ r a b g, χ r (a * b) g = χ r a g * χ r b g)
    (hsep : ∀ r, ∀ g : G, g ≠ 1 → ∃ i : F, χ r i g ≠ 1)
    (labels : J → Finset κ) (z q : J → ℂ) (t : J → κ → ℂ)
    (M A B R H : ℝ) (hm' : (m : ℝ) ≤ Real.exp M) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hr : 1 + R ≤ Real.exp H) (ht : ∀ r, (labels r).card * B ≤ m * M)
    (hn : ∀ r i, ‖x r i‖ ≤ R)
    (hu : ∀ r, 2 * Real.exp (-A) ≤ ‖z r / q r‖)
    (hz : ∀ r i a, χ r i = χ r a → ∃ j : ℤ, ∃ l ∈ labels r,
      x r i - x r a = z r * ((j : ℂ) / q r + t r l))
    (hmin : ∀ r i a, χ r i = χ r a → a ≠ i → Real.exp (-B) ≤ ‖x r i - x r a‖)
    (f : J → (Fin n → Fin N) → F) (hf : Function.Injective (fun i r => f r i))
    (v : J → G → Fin n → ZMod N) (H₀ : J → Fin n → ℂ)
    (hc : ∀ r i g, (χ r (f r i) g : ℂ) = Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r g p).val / N))
    (hx : ∀ r i, x r (f r i) = ∑ p, ((i p).val : ℂ) * H₀ r p) :
    ∃ U : Matrix (J → Fin m × G) (J → F) ℂ, ∃ D : Matrix (J → F) (J → Fin m × G) ℂ,
    D * U = 1 ∧ U * D = 1 ∧
    (∀ y i, ‖U y i‖ ≤ Real.exp (m * H) ^ Fintype.card J) ∧
    (∀ i y, ‖D i y‖ ≤ Real.exp (m * (2 * M + A + H)) ^ Fintype.card J) ∧
    (∀ y i, U y (jointIndex f hf i) = ∏ r, Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
      characterJet m (∑ p, ((i p).val : ℂ) * H₀ r p) (y r).1) := by
  have hs := fun r => label_sampling (χ r) (x r) m hm (hmul r) (hsep r)
    (labels r) (z r) (q r) (t r) M A B R H hm' hM hA hB hR hH hr
    (ht r) (hn r) (hu r) (hz r) (hmin r)
  choose L hL using hs
  have hswap := fun r => sampleSwap (χ r) (x r) (L r) (hL r).1
    (hL r).2.1 (hL r).2.2.1 (hL r).2.2.2
  let U := fun r => sampleForward (χ r) (x r) m
  let D := fun r => sampleBackward (L r)
  have hb : Real.exp (m * H) ≤ Real.exp (m * (2 * M + A + H)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
  obtain ⟨hdu, hud, _, hd, he⟩ := jointSampling U D (fun r => (hswap r).1)
    (fun r => (hswap r).2.1) (fun r y i => ((hswap r).2.2.1 y i).trans hb)
    (fun r => (hswap r).2.2.2) f hf
    (fun r y i => Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r y.2 p).val / N) *
      characterJet m (∑ p, ((i p).val : ℂ) * H₀ r p) y.1)
    (fun r => sampleGridColumn m (χ r) (x r) (f r) (v r) (H₀ r) (hc r) (hx r))
  exact ⟨jointMatrix U, jointMatrix D, hdu, hud,
    jointMatrix_bound U (fun r => (hswap r).2.2.1), hd, he⟩

end Q484.Smooth
