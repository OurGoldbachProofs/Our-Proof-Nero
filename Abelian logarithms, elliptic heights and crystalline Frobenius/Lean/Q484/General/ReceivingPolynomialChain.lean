import Q484.General.SampledPolynomialChain
import Q484.General.EndpointRanges
import Q484.General.ExtendedBounds
import Q484.General.AssignedBounds
namespace Q484.General
open Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial
variable {F X Core A Rep W J : Type} [Field F] [Fintype X] [DecidableEq X]
  [Fintype Core] [DecidableEq Core] [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
  {H m N s : ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
theorem receiving_polynomial_chain (i : Matrix ((Core × A) × Rep) X ℂ)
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
    (hi : ∀ x y, ‖input.map τ x y‖ ≤ R)
    (u v coreBound cap entryBound budget : ℝ) (digits width : ℕ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hR : 0 ≤ R) (hc : 0 ≤ coreBound)
    (hpBound : ∀ x y, ‖p x y‖ ≤ u) (hiBound : ∀ x y, ‖i x y‖ ≤ v)
    (cost : Fin (m*s) × Bool → J → ℝ)
    (hblock : ∀ t j, j ∈ S → ∀ b x y, ‖block t j b x y‖ ≤ cost t j)
    (hcore : ∀ t, (∑ j ∈ S, ‖τ (w t j)‖ * cost t j) ≤ coreBound)
    (hwidth : ∀ t, (∑ j ∈ S, fee t j) + (((c t).map τ).rank + ∑ j ∈ S, rankCost t j) ≤ width)
    (hbudget : (Fintype.card X : ℝ)^2 * v * R * u + coreBound ≤ budget)
    (hleft : (Fintype.card X : ℝ) * (v * R) ≤ cap)
    (hright : (Fintype.card X : ℝ) * (R * u) ≤ cap)
    (hcap : coreBound ≤ cap)
    (hentry : cap + 2 / (2 : ℝ)^digits ≤ entryBound) (hdigits : cap ≤ 2^digits) :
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
      (∀ i b, ((extendLetter D i b)ᵀ).rank ≤ width ∧
        ∀ x y, ‖(extendLetter D i b)ᵀ x y‖ ≤ budget) ∧
      (∀ i b k x y, EntryRange digits entryBound ((extendLetter blocks i b k)ᵀ x y)) ∧
      (∀ x y, EntryRange digits entryBound ((V * input.map τ)ᵀ.submatrix (chainEnd H m N s) id x y)) ∧
      (∀ x y, EntryRange digits entryBound (((τ scale • out.map τ) * U)ᵀ.submatrix id (chainEnd H m N s) x y)) ∧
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
  obtain ⟨B,E,D,hB,_,hsample,hmatrix⟩ := sampled_polynomial_chain i p hp τ a scale out input op w c M
    block rankCost fee err S h hr R δ hd he ha ho hi
  obtain ⟨hU,hV⟩ := assigned_bounds i p hiBound hpBound
  have hc' (t k x y) : ‖blocks t k x y‖ ≤ coreBound :=
    (assigned_weighted_bound τ w block S cost hblock t k x y).trans (hcore t)
  have hd' := extended_change_bounds U V ops B E blocks D ε r hB hu hv hR hc hU hV
    (fun t x y => (add_le_add le_rfl (he t)).trans (ha t x y)) hc' hwidth hbudget
  obtain ⟨hblocks,hl,hr'⟩ := endpoint_ranges U V (τ scale • out.map τ) (input.map τ)
    (chainEnd H m N s) blocks hu hR hc hU hV ho hi hc' hleft hright hcap hentry hdigits
  exact ⟨B,E,D,hB,hd',hblocks,hl,hr',hsample,hmatrix⟩
end Q484.General
