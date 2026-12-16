import Q484.General.ReceivingPolynomialChain
import Q484.General.EndpointRanges
import Q484.General.ExtendedBounds
import Q484.General.AssignedBounds
namespace Q484.Criterion
open Q484.General
open Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial
variable {F X Core A Rep W J : Type} [Field F] [Fintype X] [DecidableEq X]
  [Fintype Core] [DecidableEq Core] [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
  {H m N s : ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
def RegisterModel (Core Rep : Type) [Fintype Core] [DecidableEq Core]
    [Fintype Rep] [DecidableEq Rep] (H m N s copies digits width : ℕ)
    (entryBound budget tolerance : ℝ)
    (sample : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) ℂ) : Prop :=
  let ι := Fin copies × (Rep × Core)
  let Endpt := EndIndex (m*s) (Fintype.card (sliceData H m N s))
  ∃ (blocks : ℕ → Fin 2 → Fin copies → Matrix Core Core ℂ)
    (change : ℕ → Fin 2 → Matrix ι ι ℂ)
    (right : Matrix ι Endpt ℂ)
    (left : Matrix Endpt ι ℂ)
    (model : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) ℂ),
    (∀ j b h i l, EntryRange digits entryBound (blocks j b h i l)) ∧
    (∀ j b, (change j b).rank ≤ width) ∧
    (∀ j b i l, ‖change j b i l‖ ≤ budget) ∧
    (∀ i l, EntryRange digits entryBound (right i l)) ∧
    (∀ i l, EntryRange digits entryBound (left i l)) ∧
    (∀ i l, ‖sample i l - model i l‖ ≤ tolerance) ∧
    ∀ (j : SliceSlot H m N s),
      (left * gaugeProduct (fun i =>
        let letter := chainLetter (sliceWord H m N s j) i
        assignedBlocks (repeatedInput Rep (blocks i letter)) + change i letter) (m*s) * right)
        (sliceOutput H m N s j) (sliceInput H m N s j) = model j.1 j.2

theorem polynomial_register_model (i : Matrix ((Core × A) × Rep) X ℂ)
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
    (hentry : cap + 2 / (2 : ℝ)^digits ≤ entryBound) (hdigits : cap ≤ 2^digits)
    (tolerance : ℝ) (htol : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ tolerance) :
    let poly := fun t => (∑ j ∈ S, (C (w t j) : MvPolynomial W F) • op t j) + (c t).map C
    RegisterModel Core Rep H m N s (Fintype.card A) digits width entryBound budget tolerance
      ((scale • (sliceMatrix poly word (out.map C) (input.map C)).map (eval a)).map τ) := by
  intro poly
  have hmodel := receiving_polynomial_chain i p hp τ a scale out input op w c M block rankCost fee
    err S h hr R δ hd he ha ho hi u v coreBound cap entryBound budget digits width hu hv hR hc
    hpBound hiBound cost hblock hcore hwidth hbudget hleft hright hcap hentry hdigits
  obtain ⟨B,E,D,_,hchange,hblocks,hl,hr',hsample,hmatrix⟩ := hmodel
  let P := inclusion (assignedEquiv Core A Rep).toEmbedding
  let U := p * P.transpose
  let V := P * i
  let blocks := fun t b => ∑ j ∈ S, τ (w t j) • block t j ((Fintype.equivFin A).symm b)
  exact ⟨fun j b k => (extendLetter blocks j b k)ᵀ, fun j b => (extendLetter D j b)ᵀ,
    ((τ scale • out.map τ) * U)ᵀ.submatrix id (chainEnd H m N s),
    (V * input.map τ)ᵀ.submatrix (chainEnd H m N s) id,
    sliceMatrix B word (τ scale • out.map τ) (input.map τ),
    hblocks, fun j b => (hchange j b).1, fun j b => (hchange j b).2, hr', hl,
    fun x y => (hsample x y).trans htol, hmatrix⟩

end Q484.Criterion
