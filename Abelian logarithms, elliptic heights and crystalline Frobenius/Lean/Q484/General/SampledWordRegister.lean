import Q484.General.ActualWordRegister
import Q484.Smooth.FlattenDigits
namespace Q484.General
open Q484.Local
open Q484.Upper Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Matrix MvPolynomial
variable {F X Core A Rep W : Type} [Field F] [Fintype X] [DecidableEq X]
  [Fintype Core] [DecidableEq Core] [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
  {H m N s : ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
theorem sampled_word_register_model {Ξ : Type}
    {n rows r : ℕ} {k m₂ : ℕ}
    (Z : Ξ → Matrix X X F)
    (encode : Fin (m*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (U r₁ : ℕ) (x bound B₁ b₁ α B : ℝ)
    (τ : F →+* ℂ) (a : W → F) (scale : F)
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (digitsOf : Fin (m*s) × Bool → ℤ → List Ξ)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (π : Equiv.Perm X) (correction : Matrix X X F)
    (raw : Fin (m*s) × Bool → ℤ → Matrix X X (MvPolynomial W F))
    (lift : Fin (m*s) × Bool → ℤ → Matrix X X F)
    (fiber : OrbitFiber (m₂ := m₂) Z τ encode Core A Rep U r₁ x bound B₁ b₁ α)
    (hB : 1 ≤ B) (hα : 0 ≤ α) (hb₁ : b₁ + α ≤ B)
    (hk : 0 < k)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter m₂ l ∧ encode t l = q)
    (hrep : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters m₂ d).map (encode t))
    (hshift : ∀ t j, j ∈ waveIndices x → (raw t (u t j)).map (eval a) = ((digitsOf t (u t j)).map Z).prod)
    (liftError : Fin (m*s) × Bool → ℕ → ℝ)
    (hlift : ∀ t j, j ∈ waveIndices x → ∀ x y, ‖(lift t (u t j)).map τ x y‖ ≤ liftError t j)
    (R δ : ℝ) (hd : 0 ≤ δ)
    (he : ∀ t, (∑ j ∈ waveIndices x, ‖τ (w t j)‖ * ((digitsOf t (u t j)).length * (Fintype.card X * B)^(digitsOf t (u t j)).length * α + liftError t j)) ≤ δ)
    (ha : ∀ t row col, ‖(((∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W F) • (waveShear π (raw t (u t j)) * (waveShear π correction).map C + (lift t (u t j)).map C)) +
      (c t).map C).map (eval a)).map τ row col‖ + δ ≤ R)
    (ho : ∀ x y, ‖(τ scale • out.map τ) x y‖ ≤ R)
    (hi : ∀ x y, ‖input.map τ x y‖ ≤ R)
    (coreBound cap entryBound budget : ℝ) (digits width : ℕ)
    (hb : 0 ≤ bound) (hR : 0 ≤ R) (hc : 0 ≤ coreBound)
    (hcore : ∀ t, (∑ j ∈ waveIndices x, ‖τ (w t j)‖ * ((Fintype.card Core:ℝ) * B₁)^(digitsOf t (u t j)).length) ≤ coreBound)
    (hrank : ∀ t, ((c t).map τ).rank ≤ r)
    (hn : 0 < n) (hcorrection : (1 - correction).rank * n ≤ 2 * rows * Fintype.card X)
    (hcost : r * n + 2 * rows * Fintype.card X ≤ r₁ * n)
    (hwidth : ⌊(Fintype.card A:ℝ)*Fintype.card Rep*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊ ≤ width)
    (hbudget : (Fintype.card X : ℝ)^2 * bound * R * bound + coreBound ≤ budget)
    (hleft : (Fintype.card X : ℝ) * (bound * R) ≤ cap)
    (hright : (Fintype.card X : ℝ) * (R * bound) ≤ cap)
    (hcap : coreBound ≤ cap)
    (hentry : cap + 2 / (2 : ℝ)^digits ≤ entryBound) (hdigits : cap ≤ 2^digits)
    (tolerance : ℝ) (htol : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ tolerance) :
    let poly := fun t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W F) • (waveShear π (raw t (u t j)) * (waveShear π correction).map C + (lift t (u t j)).map C)) + (c t).map C
    RegisterModel Core Rep H m N s (Fintype.card A) digits width entryBound budget tolerance
      ((scale • (sliceMatrix poly word (out.map C) (input.map C)).map (eval a)).map τ) := by
  refine actual_word_register_model Z encode U r₁ x bound B₁ b₁ α B τ a scale out input w c
    (fun t j => digitsOf t (u t j)) u π correction raw lift fiber hB hα hb₁ ?_ ?_ hshift
    liftError hlift R δ hd he ha ho hi coreBound cap entryBound budget digits width
    hb hR hc hcore hrank hn hcorrection hcost hwidth hbudget hleft hright hcap hentry hdigits tolerance htol
  · intro t j hj
    obtain ⟨d,hd⟩ := hrep t (u t j) (hu t j hj)
    have hlength : (digitsOf t (u t j)).length = k * (3 * 2^k) := by
      rw [hd, List.length_map, digitLetters_length]
    refine ⟨?_, hlength.le⟩
    intro hem
    rw [hem, List.length_nil] at hlength
    exact (show 0 < k * (3 * 2^k) by positivity).ne hlength
  · intro t j _ q hq
    obtain ⟨l,hl,he⟩ := hmem t (u t j) q hq
    exact ⟨t,l,hl,he⟩
end Q484.General
