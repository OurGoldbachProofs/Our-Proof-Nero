import Q484.General.ScaledSample
import Q484.General.PolynomialChain
namespace Q484.General
open Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial
variable {F X Core A Rep W J : Type} [Field F] [Fintype X] [DecidableEq X]
  [Fintype Core] [DecidableEq Core] [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
  {H m N s : ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
theorem sampled_polynomial_chain (i : Matrix ((Core × A) × Rep) X ℂ)
    (p : Matrix X ((Core × A) × Rep) ℂ) (hp : p * i = 1)
    (τ : F →+* ℂ) (a : W → F) (scale : F)
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (op : Fin (m*s) × Bool → J → Matrix X X (MvPolynomial W F))
    (w : Fin (m*s) × Bool → J → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (M : Fin (m*s) × Bool → J → Matrix X X ℂ)
    (block : Fin (m*s) × Bool → J → A → Matrix Core Core ℂ)
    (rankCost fee : Fin (m*s) × Bool → J → ℕ) (err : Fin (m*s) × Bool → J → ℝ) (S : Finset J)
    (h : ∀ t j, j ∈ S → ∃ L E : Matrix X X ℂ,
      ((op t j).map (eval a)).map τ = M t j + L + E ∧
      L.rank ≤ rankCost t j ∧ ∀ x y, ‖E x y‖ ≤ err t j)
    (hr : ∀ t j, j ∈ S → (i * M t j * p -
      repeatedBlock Rep (Matrix.blockDiagonal (block t j))).rank ≤ fee t j)
    (R δ : ℝ) (hd : 0 ≤ δ)
    (he : ∀ t, (∑ j ∈ S, ‖τ (w t j)‖ * err t j) ≤ δ)
    (ha : ∀ t x y, ‖(((∑ j ∈ S, (C (w t j) : MvPolynomial W F) • op t j) +
      (c t).map C).map (eval a)).map τ x y‖ + δ ≤ R)
    (ho : ∀ x y, ‖(τ scale • out.map τ) x y‖ ≤ R)
    (hi : ∀ x y, ‖input.map τ x y‖ ≤ R) :
    let P := inclusion (assignedEquiv Core A Rep).toEmbedding
    let U := p * P.transpose
    let V := P * i
    let ops := fun t => (((∑ j ∈ S, (C (w t j) : MvPolynomial W F) • op t j) +
      (c t).map C).map (eval a)).map τ
    let blocks := fun t b => ∑ j ∈ S, τ (w t j) • block t j ((Fintype.equivFin A).symm b)
    let ε := fun t => ∑ j ∈ S, ‖τ (w t j)‖ * err t j
    let r := fun t => (∑ j ∈ S, fee t j) + (((c t).map τ).rank + ∑ j ∈ S, rankCost t j)
    let poly := fun t => (∑ j ∈ S, (C (w t j) : MvPolynomial W F) • op t j) + (c t).map C
    ∃ B E : Fin (m*s) × Bool → Matrix X X ℂ,
    ∃ D : Fin (m*s) × Bool → Matrix (Fin (Fintype.card A) × (Rep × Core)) (Fin (Fintype.card A) × (Rep × Core)) ℂ,
      (∀ t, ops t = B t + E t ∧ (∀ x y, ‖E t x y‖ ≤ ε t) ∧
        V * B t * U = assignedBlocks (repeatedInput Rep (blocks t)) + D t ∧ (D t).rank ≤ r t) ∧
      (∀ i b, ((extendLetter D i b)ᵀ).rank ≤ extendLetter r i b) ∧
      (∀ x y, ‖τ ((scale • (sliceMatrix poly word (out.map C) (input.map C)).map (eval a)) x y) -
        sliceMatrix B word (τ scale • out.map τ) (input.map τ) x y‖ ≤
        (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
          ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ) ∧
      ∀ j : SliceSlot H m N s,
        ((V * input.map τ)ᵀ.submatrix (chainEnd H m N s) id * gaugeProduct (fun i =>
          let b := chainLetter (sliceWord H m N s j) i
          assignedBlocks (repeatedInput Rep (fun k => (extendLetter blocks i b k)ᵀ)) +
            (extendLetter D i b)ᵀ) (m*s) * ((τ scale • out.map τ) * U)ᵀ.submatrix id (chainEnd H m N s))
          (sliceOutput H m N s j) (sliceInput H m N s j) =
          sliceMatrix B word (τ scale • out.map τ) (input.map τ) j.1 j.2 := by
  intro P U V ops blocks ε r poly
  obtain ⟨B,E,D,hB,hrank,hmatrix⟩ := polynomial_chain i p hp τ a scale out input op w c M
    block rankCost fee err S h hr
  refine ⟨B,E,D,hB,hrank,?_,hmatrix⟩
  exact scaled_sample_error τ a scale poly out input B E R δ (fun t => (hB t).1)
    (fun t x y => ((hB t).2.1 x y).trans (he t)) ha ho hi hd
end Q484.General
