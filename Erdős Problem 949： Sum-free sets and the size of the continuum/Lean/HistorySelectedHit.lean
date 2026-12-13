import HistoryCandidateHit
import Selected949
import DoubleLeaf
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Cohen Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Double
open E949.External E949.Restriction E949.Restriction.Padding
variable {M ι : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {κ E : M} {branch : M → M} {mark : M → M → M}
    {height closed : M → M} {coarse : M → M → M → M} {fine : M → M → M}
    {Q : M} {b low maximum exactPalette typePalette : M → M}
    (h : Input κ E branch mark height closed coarse fine Q b low maximum exactPalette typePalette)

include h in
theorem Input.candidate_hit (wf : WellFounded (L_ZFC.Mem (M := M)))
    (K : Data ι (Level M)) {idx : ι → M} (hi : Function.Injective idx)
    {rank : M → M → M} {cover : M → M → M → Prop}
    (heightOrd : ∀ u, u ∈ₘ κ → IsOrdinalM (height u))
    (hr : DefFn2 M rank) (rankOrd : ∀ x, x ∈ₘ κ → ∀ y, y ∈ₘ κ → IsOrdinalM (rank x y))
    (sym : ∀ a b, rank a b = rank b a)
    (strong : Prep.Strong κ (fun x y c => rank x y = c))
    (late : Prep.Late κ (fun a b c => rank a b = c))
    (leaf : Prep.Leaf κ height (fun u v c => rank u v = c) cover)
    {P : M → Piece ι} {w : M → ι → ℚ}
    (read : ReadGroup K idx Level.val E branch height closed rank fine P w)
    (ge : ∀ a b, a ≠ b → K.ht a ≤ K.pair a b)
    (close : ∀ a b z, a ≠ b → cover (idx a) (idx b) (idx z) → z ∈ K.closure a b)
    (neg : ∀ x, x ∈ₘ E → w x ∉ (P x).spectrum)
    (dbl : ∀ x, x ∈ₘ E → w x + w x ∉ (P x).spectrum)
    (nonzero : ∀ x, x ∈ₘ E → ∀ a, (∃ q, opairM a q ∈ₘ x) → ∃ ξ, idx ξ = a ∧ w x ξ ≠ 0)
    (mirror : ∀ x y, x ∈ₘ E → y ∈ₘ E → ∀ R J L,
      branch x ∩ₘ branch y = R → coarse R J x = coarse R L y →
      ∃ f send, Mirror K (P x) (P y) f send ∧ send (pull Subtype.val (w x)) = pull Subtype.val (w y)) :
    CandidateHit E K P w := by
  obtain ⟨I,R,size,group,root,top,sys,S,scoords,i,j,u,v,ii,jj,ij,hu,hv,above,hits,bound,cov⟩ :=
    h.selected wf K hi heightOrd hr rankOrd sym strong late leaf
  exact sys.candidate_hit read strong ge close scoords neg dbl nonzero
    (fun x y ex ey J L _ _ => mirror x y ex ey R J L) ii jj ij hu hv above hits bound cov

#print axioms Input.candidate_hit
end E949.Double
