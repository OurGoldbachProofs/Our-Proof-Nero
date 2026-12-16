import Q484.General.FiberLetter
import Q484.General.PolynomialChain
namespace Q484.General
open Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial
variable {F X Core A Rep W J : Type} [Field F] [Fintype X] [DecidableEq X]
  [Fintype Core] [DecidableEq Core] [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
  {H m N s : ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

open Q484.Upper Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096

theorem fiber_chain {Ξ : Type} {m₂ k₁ : ℕ}
    (Z : Ξ → Matrix X X F)
    (encode : Fin (m*s) × Bool → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ)
    (budget r₁ : ℕ) (x bound B₁ b₁ α : ℝ)
    (τ : F →+* ℂ) (a : W → F) (scale : F)
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (op : Fin (m*s) × Bool → J → Matrix X X (MvPolynomial W F))
    (w : Fin (m*s) × Bool → J → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (index : Fin (m*s) × Bool → J → Ξ) (S : Finset J)
    (fiber : OrbitFiber (m₂ := m₂) Z τ encode Core A Rep budget r₁ x bound B₁ b₁ α)
    (allowed : ∀ t j, j ∈ S → ∃ t' l, boundedLetter m₂ l ∧ encode t' l = index t j)
    (hop : ∀ t j, j ∈ S → (op t j).map (eval a) = Z (index t j)) :
    let n := k₁ * (3 * 2^k₁)
    ∃ (U₀ : Ξ → Matrix X X ℂ) (M : Ξ → A → Matrix Core Core ℂ)
      (i : Matrix ((Core × A) × Rep) X ℂ) (p : Matrix X ((Core × A) × Rep) ℂ)
      (err fee : ℕ),
      p * i = 1 ∧ (∀ u v, ‖i u v‖ ≤ bound) ∧ (∀ u v, ‖p u v‖ ≤ bound) ∧
      (∀ j b u v, ‖M j b u v‖ ≤ B₁) ∧
      (∀ t j, j ∈ S → ∀ u v, ‖U₀ (index t j) u v‖ ≤ b₁) ∧
      n * (err + fee) ≤ 2^(budget^2) ∧
      ((r₁ + (waveIndices x).card * (n * (err + fee)) : ℕ):ℝ) ≤
        (Fintype.card A:ℝ)*Fintype.card Rep*Fintype.card Core*((budget:ℝ)^500)⁻¹ ∧
    let P := inclusion (assignedEquiv Core A Rep).toEmbedding
    let U := p * P.transpose
    let V := P * i
    let ops := fun t => (((∑ j ∈ S, (C (w t j) : MvPolynomial W F) • op t j) +
      (c t).map C).map (eval a)).map τ
    let blocks := fun t b => ∑ j ∈ S, τ (w t j) • M (index t j) ((Fintype.equivFin A).symm b)
    let ε := fun t => ∑ j ∈ S, ‖τ (w t j)‖ * α
    let r := fun t => (∑ _j ∈ S, fee) + (((c t).map τ).rank + ∑ _j ∈ S, err)
    ∃ B E : Fin (m*s) × Bool → Matrix X X ℂ,
    ∃ D : Fin (m*s) × Bool → Matrix (Fin (Fintype.card A) × (Rep × Core)) (Fin (Fintype.card A) × (Rep × Core)) ℂ,
      (∀ t, ops t = B t + E t ∧ (∀ x y, ‖E t x y‖ ≤ ε t) ∧
        V * B t * U = assignedBlocks (repeatedInput Rep (blocks t)) + D t ∧ (D t).rank ≤ r t) ∧
      (∀ i b, ((extendLetter D i b)ᵀ).rank ≤ extendLetter r i b) ∧
      ∀ j : SliceSlot H m N s,
        ((V * input.map τ)ᵀ.submatrix (chainEnd H m N s) id * gaugeProduct (fun i =>
          let b := chainLetter (sliceWord H m N s j) i
          assignedBlocks (repeatedInput Rep (fun k => (extendLetter blocks i b k)ᵀ)) +
            (extendLetter D i b)ᵀ) (m*s) * ((τ scale • out.map τ) * U)ᵀ.submatrix id (chainEnd H m N s))
          (sliceOutput H m N s j) (sliceInput H m N s j) =
          sliceMatrix B word (τ scale • out.map τ) (input.map τ) j.1 j.2 := by
  intro n
  obtain ⟨U₀,M,i,p,err,fee,hpi,hi,hp,hM,hn,ht,letters⟩ :=
    fiber_letter Z τ encode Core A Rep budget r₁ x bound B₁ b₁ α fiber
  have spec := fun t => letters a (op t) (index t) S (allowed t) (hop t)
  refine ⟨U₀,M,i,p,err,fee,hpi,hi,hp,hM,fun t => (spec t).2.2,hn,ht,?_⟩
  exact polynomial_chain i p hpi τ a scale out input op w c
    (fun t j => U₀ (index t j)) (fun t j => M (index t j))
    (fun _ _ => err) (fun _ _ => fee) (fun _ _ => α) S
    (fun t => (spec t).1) (fun t => (spec t).2.1)

end Q484.General
