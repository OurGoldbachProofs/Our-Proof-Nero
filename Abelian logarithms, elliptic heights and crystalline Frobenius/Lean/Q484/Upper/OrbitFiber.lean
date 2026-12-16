import Q484.Upper.AssembleFibers
namespace Q484.Upper
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def OrbitFiber {K Ξ X : Type} [Field K] [Fintype X] [DecidableEq X]
    {m₂ k₁ s : ℕ}
    (Z : Ξ → Matrix X X K) (ψ : K →+* ℂ)
    (encode : Fin s × Bool → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ)
    (Y A I : Type) [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I]
    (U r₁ : ℕ) (x bound B₁ b₁ α : ℝ) : Prop :=
    let n := k₁ * (3 * 2^k₁)
      ∃ (U₀ : Ξ → Matrix X X ℂ) (M : Ξ → A → Matrix Y Y ℂ)
        (cost rankCost : Ξ → ℕ) (err fee : ℕ),
      (∀ t l, boundedLetter m₂ l →
        let j := encode t l
        ∃ L E : Matrix X X ℂ, (Z j).map ψ = U₀ j + L + E ∧
          L.rank ≤ rankCost j ∧ (∀ a b, ‖U₀ j a b‖ ≤ b₁) ∧ ∀ a b, ‖E a b‖ ≤ α) ∧
      (∃ i : Matrix ((Y × A) × I) X ℂ, ∃ p : Matrix X ((Y × A) × I) ℂ, p * i = 1 ∧
        (∀ a b, ‖i a b‖ ≤ bound) ∧ (∀ a b, ‖p a b‖ ≤ bound) ∧
        ∀ w : List Ξ, (i * (w.map U₀).prod * p -
          repeatedBlock I (Matrix.blockDiagonal (fun a => (w.map fun l => M l a).prod))).rank ≤
          (if w.isEmpty then Fintype.card ((Y × A) × I) - Fintype.card X else 0) +
            (w.map cost).sum) ∧
      (∀ j a i l, ‖M j a i l‖ ≤ B₁) ∧
      (∀ t l, boundedLetter m₂ l →
        rankCost (encode t l) ≤ err ∧ cost (encode t l) ≤ fee) ∧
      n * (err + fee) ≤ 2^(U^2) ∧
      ((r₁ + (waveIndices x).card * (n * (err + fee)) : ℕ):ℝ) ≤
        (Fintype.card A:ℝ)*Fintype.card I*Fintype.card Y*((U:ℝ)^500)⁻¹

end Q484.Upper
