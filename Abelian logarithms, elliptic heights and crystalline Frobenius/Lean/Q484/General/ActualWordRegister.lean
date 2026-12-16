import Q484.General.CorrectionTransfer
import Q484.General.PermutedFiber
import Q484.General.ShearedWordRegister
namespace Q484.General
open Q484.Local
open Q484.Upper Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Matrix MvPolynomial
variable {F X Core A Rep W : Type} [Field F] [Fintype X] [DecidableEq X]
  [Fintype Core] [DecidableEq Core] [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
  {H m N s : ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
theorem actual_word_register_model {Ξ : Type}
    {n rows r : ℕ} {k m₂ d : ℕ}
    (Z : Ξ → Matrix X X F)
    (encode : Fin d × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (U r₁ : ℕ) (x bound B₁ b₁ α B : ℝ)
    (τ : F →+* ℂ) (a : W → F) (scale : F)
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (index : Fin (m*s) × Bool → ℕ → List Ξ)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (π : Equiv.Perm X) (correction : Matrix X X F)
    (raw : Fin (m*s) × Bool → ℤ → Matrix X X (MvPolynomial W F))
    (lift : Fin (m*s) × Bool → ℤ → Matrix X X F)
    (fiber : OrbitFiber (m₂ := m₂) Z τ encode Core A Rep U r₁ x bound B₁ b₁ α)
    (hB : 1 ≤ B) (hα : 0 ≤ α) (hb₁ : b₁ + α ≤ B)
    (hlen : ∀ t j, j ∈ waveIndices x → index t j ≠ [] ∧ (index t j).length ≤ k * (3 * 2^k))
    (allowed : ∀ t j, j ∈ waveIndices x → ∀ q ∈ index t j, ∃ t₀ l, boundedLetter m₂ l ∧ encode t₀ l = q)
    (hshift : ∀ t j, j ∈ waveIndices x → (raw t (u t j)).map (eval a) = ((index t j).map Z).prod)
    (liftError : Fin (m*s) × Bool → ℕ → ℝ)
    (hlift : ∀ t j, j ∈ waveIndices x → ∀ x y, ‖(lift t (u t j)).map τ x y‖ ≤ liftError t j)
    (R δ : ℝ) (hd : 0 ≤ δ)
    (he : ∀ t, (∑ j ∈ waveIndices x, ‖τ (w t j)‖ * ((index t j).length * (Fintype.card X * B)^(index t j).length * α + liftError t j)) ≤ δ)
    (ha : ∀ t row col, ‖(((∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W F) • (waveShear π (raw t (u t j)) * (waveShear π correction).map C + (lift t (u t j)).map C)) +
      (c t).map C).map (eval a)).map τ row col‖ + δ ≤ R)
    (ho : ∀ x y, ‖(τ scale • out.map τ) x y‖ ≤ R)
    (hi : ∀ x y, ‖input.map τ x y‖ ≤ R)
    (coreBound cap entryBound budget : ℝ) (digits width : ℕ)
    (hb : 0 ≤ bound) (hR : 0 ≤ R) (hc : 0 ≤ coreBound)
    (hcore : ∀ t, (∑ j ∈ waveIndices x, ‖τ (w t j)‖ * ((Fintype.card Core:ℝ) * B₁)^(index t j).length) ≤ coreBound)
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
  refine shared_word_register_model (fun j => waveShear π (Z j)) encode U r₁ x bound B₁ b₁ α B
    τ a scale out input w c index (waveIndices x) (permuted_fiber π fiber) hB hα hb₁ hlen allowed
    (fun t j => waveShear π (raw t (u t j))) (fun _ => waveShear π correction)
    (fun t j => lift t (u t j))
    (fun t j hj => permuted_eval_product π Z (index t j) (raw t (u t j)) a (hshift t j hj))
    liftError hlift R δ hd he ha ho hi coreBound cap entryBound budget digits width
    hb hR hc hcore ?_ hbudget hleft hright hcap hentry hdigits tolerance htol
  intro t
  exact Or.inr ⟨(Nat.add_le_add (hrank t) le_rfl).trans
    (correction_budget π τ correction hn hcorrection hcost), le_rfl, hwidth⟩
end Q484.General
