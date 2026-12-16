import Q484.General.SharedPolynomialLetter
import Q484.Criterion.RegisterModel
namespace Q484.General
open Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial
variable {F X Core A Rep W J : Type} [Field F] [Fintype X] [DecidableEq X]
  [Fintype Core] [DecidableEq Core] [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
  {H m N s : ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
theorem shared_register_model (i : Matrix ((Core × A) × Rep) X ℂ)
    (p : Matrix X ((Core × A) × Rep) ℂ) (hp : p * i = 1)
    (τ : F →+* ℂ) (a : W → F) (scale : F)
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (op : Fin (m*s) × Bool → J → Matrix X X (MvPolynomial W F))
    (w : Fin (m*s) × Bool → J → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (M : Fin (m*s) × Bool → J → Matrix X X ℂ)
    (block : Fin (m*s) × Bool → J → A → Matrix Core Core ℂ)
    (rankCost fee : Fin (m*s) × Bool → J → ℕ) (err : Fin (m*s) × Bool → J → ℝ) (S : Finset J)
    (corr : Fin (m*s) × Bool → Matrix X X F)
    (lift : Fin (m*s) × Bool → J → Matrix X X F)
    (η : Fin (m*s) × Bool → J → ℝ)
    (hlift : ∀ t j, j ∈ S → ∀ x y, ‖(lift t j).map τ x y‖ ≤ η t j)
    (h : ∀ t j, j ∈ S → ∃ L E : Matrix X X ℂ,
      ((op t j).map (eval a)).map τ = M t j + L + E ∧
      L.rank ≤ rankCost t j ∧ ∀ x y, ‖E x y‖ ≤ err t j)
    (hr : ∀ t j, j ∈ S → (i * M t j * p -
      repeatedBlock Rep (Matrix.blockDiagonal (block t j))).rank ≤ fee t j)
    (R δ : ℝ) (hd : 0 ≤ δ)
    (he : ∀ t, (∑ j ∈ S, ‖τ (w t j)‖ * (err t j + η t j)) ≤ δ)
    (ha : ∀ t x y, ‖(((∑ j ∈ S, (C (w t j) : MvPolynomial W F) • (op t j * (corr t).map C + (lift t j).map C)) +
      (c t).map C).map (eval a)).map τ x y‖ + δ ≤ R)
    (ho : ∀ x y, ‖(τ scale • out.map τ) x y‖ ≤ R)
    (hi : ∀ x y, ‖input.map τ x y‖ ≤ R)
    (u v coreBound cap entryBound budget : ℝ) (digits width : ℕ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hR : 0 ≤ R) (hc : 0 ≤ coreBound)
    (hpBound : ∀ x y, ‖p x y‖ ≤ u) (hiBound : ∀ x y, ‖i x y‖ ≤ v)
    (cost : Fin (m*s) × Bool → J → ℝ)
    (hblock : ∀ t j, j ∈ S → ∀ b x y, ‖block t j b x y‖ ≤ cost t j)
    (hcore : ∀ t, (∑ j ∈ S, ‖τ (w t j)‖ * cost t j) ≤ coreBound)
    (hwidth : ∀ t, (∑ j ∈ S, fee t j) + (((c t).map τ).rank + ∑ j ∈ S, rankCost t j) + ((corr t).map τ - 1).rank ≤ width)
    (hbudget : (Fintype.card X : ℝ)^2 * v * R * u + coreBound ≤ budget)
    (hleft : (Fintype.card X : ℝ) * (v * R) ≤ cap)
    (hright : (Fintype.card X : ℝ) * (R * u) ≤ cap)
    (hcap : coreBound ≤ cap)
    (hentry : cap + 2 / (2 : ℝ)^digits ≤ entryBound) (hdigits : cap ≤ 2^digits)
    (tolerance : ℝ) (htol : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ tolerance) :
    let poly := fun t => (∑ j ∈ S, (C (w t j) : MvPolynomial W F) • (op t j * (corr t).map C + (lift t j).map C)) + (c t).map C
    RegisterModel Core Rep H m N s (Fintype.card A) digits width entryBound budget tolerance
      ((scale • (sliceMatrix poly word (out.map C) (input.map C)).map (eval a)).map τ) := by
  intro poly
  let P := inclusion (assignedEquiv Core A Rep).toEmbedding
  let U := p * P.transpose
  let V := P * i
  let ops := fun t => ((poly t).map (eval a)).map τ
  let blocks := fun t b => ∑ j ∈ S, τ (w t j) • block t j ((Fintype.equivFin A).symm b)
  let ε := fun t => ∑ j ∈ S, ‖τ (w t j)‖ * (err t j + η t j)
  let r := fun t => (∑ j ∈ S, fee t j) + (((c t).map τ).rank + ∑ j ∈ S, rankCost t j) + ((corr t).map τ - 1).rank
  obtain ⟨B,E,D,hB,_,hmatrix⟩ := matrix_chain_family ops (τ scale • out.map τ) (input.map τ) U V blocks ε r
    (padded_retraction _ p i hp) (fun t =>
      (shared_polynomial_letter i p hp τ a (op t) (w t) (c t) (M t) (block t)
        (rankCost t) (fee t) (err t) S (corr t) (lift t) (η t) (hlift t) (h t) (hr t)).2)
  have hsample := scaled_sample_error τ a scale poly out input B E R δ (fun t => (hB t).1)
    (fun t x y => ((hB t).2.1 x y).trans (he t)) ha ho hi hd
  obtain ⟨hU,hV⟩ := assigned_bounds i p hiBound hpBound
  have hc' (t k x y) : ‖blocks t k x y‖ ≤ coreBound :=
    (assigned_weighted_bound τ w block S cost hblock t k x y).trans (hcore t)
  have hd' := extended_change_bounds U V ops B E blocks D ε r hB hu hv hR hc hU hV
    (fun t x y => (add_le_add le_rfl (he t)).trans (ha t x y)) hc' hwidth hbudget
  obtain ⟨hblocks,hl,hr'⟩ := endpoint_ranges U V (τ scale • out.map τ) (input.map τ)
    (chainEnd H m N s) blocks hu hR hc hU hV ho hi hc' hleft hright hcap hentry hdigits
  exact ⟨fun j b k => (extendLetter blocks j b k)ᵀ, fun j b => (extendLetter D j b)ᵀ,
    ((τ scale • out.map τ) * U)ᵀ.submatrix id (chainEnd H m N s),
    (V * input.map τ)ᵀ.submatrix (chainEnd H m N s) id,
    sliceMatrix B word (τ scale • out.map τ) (input.map τ),
    hblocks, fun j b => (hd' j b).1, fun j b => (hd' j b).2, hr', hl,
    fun x y => (hsample x y).trans htol, hmatrix⟩

end Q484.General
