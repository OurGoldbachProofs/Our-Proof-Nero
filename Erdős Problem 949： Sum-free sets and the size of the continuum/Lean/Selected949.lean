import HistoryFiltered
import DoubleLeaf
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Cohen Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Double
open E949.External
variable {M ι : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {κ E : M} {branch : M → M} {mark : M → M → M}
    {height closed : M → M} {coarse : M → M → M → M} {fine : M → M → M}
    {Q : M} {b low maximum exactPalette typePalette : M → M}
    (h : Input κ E branch mark height closed coarse fine Q b low maximum exactPalette typePalette)

include h in
theorem Input.selected (wf : WellFounded (L_ZFC.Mem (M := M)))
    (K : Data ι (Level M)) {idx : ι → M} (hi : Function.Injective idx)
    {rank : M → M → M} {cover : M → M → M → Prop}
    (heightOrd : ∀ u, u ∈ₘ κ → IsOrdinalM (height u))
    (hr : DefFn2 M rank) (rankOrd : ∀ x, x ∈ₘ κ → ∀ y, y ∈ₘ κ → IsOrdinalM (rank x y))
    (sym : ∀ a b, rank a b = rank b a)
    (strong : Prep.Strong κ (fun x y c => rank x y = c))
    (late : Prep.Late κ (fun a b c => rank a b = c))
    (leaf : Prep.Leaf κ height (fun u v c => rank u v = c) cover) :
    ∃ I R : M, ∃ size group root top : M → M,
      System κ E I R size group root top branch mark height closed coarse fine ∧
      ∃ S : Finset ι, (∀ a, a ∈ S ↔ idx a ∈ₘ R) ∧
      ∃ i j x y, i ∈ₘ I ∧ j ∈ₘ I ∧ i ∈ₘ j ∧ x ∈ₘ group i ∧ y ∈ₘ group j ∧
      (Ranked.rank K.ht K.pair S).val ∈ₘ i ∧
      hitsRoot root branch R (Ranked.rank K.ht K.pair S).val rank i y ∧
      (∀ b, b ∈ₘ (branch y \ₘ R) → top j ⊆ₘ rank (mark (root i) x) b) ∧
      (∀ z, z ∈ₘ R → cover (mark (root i) x) (mark (root j) y) z) := by
  classical
  let coords (r : M) : Finset ι := if hr : IsFiniteM r then
    (((finite_absolute wf r).mp hr).preimage hi.injOn).toFinset else ∅
  obtain ⟨I,R,size,group,root,top,m,k,sys,hk,L,suf,above⟩ :=
    h.systemLeaf leaf (fun r => (Ranked.rank K.ht K.pair (coords r)).val)
      (fun r _ _ => (Ranked.rank K.ht K.pair (coords r)).mem)
  obtain ⟨i,j,x,y,ii,jj,ij,hx,hy,hits,bound,cov,_⟩ :=
    filtered sys heightOrd hr rankOrd sym strong (Ranked.rank K.ht K.pair (coords R)).mem hk L suf late
  refine ⟨I,R,size,group,root,top,sys,coords R,?_,i,j,x,y,ii,jj,ij,hx,hy,above i ii,hits,bound,cov⟩
  intro a
  simp [coords,sys.finite,members]
#print axioms Input.selected
end E949.Double
