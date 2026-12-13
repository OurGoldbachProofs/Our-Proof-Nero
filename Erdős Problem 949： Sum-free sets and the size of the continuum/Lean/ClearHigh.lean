import Level949
import MatrixCC
import EncPosetMerge
import HistoryCommon
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949
open External Enc
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {ι : Type} {idx : ι → M} {rat : ℚ → M}
  {K : External.Data ι (Level M)} {P Q : Piece ι} {p q : M}

theorem coord_iff (hi : Function.Injective idx) (rep : RepPiece idx rat p P)
    (x : ι) : idx x ∈ₘ fstM p ↔ x ∈ P.coords := by
  change idx x ∈ members (fstM p) ↔ _
  rw [rep.2.1,Set.mem_image]
  exact ⟨by rintro ⟨y,h,e⟩; exact hi e ▸ h,fun h => ⟨x,h,rfl⟩⟩

theorem clear_high (hi : Function.Injective idx) (rp : RepPiece idx rat p P)
    (rq : RepPiece idx rat q Q) {r : M} (eq : fstM p ∩ₘ fstM q = r)
    {rank : M → M → M} (pair : ∀ a b, rank (idx a) (idx b) = (K.pair a b).val)
    {F d : M}
    (bound : ∀ i, idx i ∈ₘ r → (K.ht i).val ⊆ₘ d)
    (covers : ∀ i j, idx i ∈ₘ r → idx j ∈ₘ r → i ≠ j →
      ∀ z ∈ K.closure i j, idx z ∈ₘ F)
    (left : (fstM p ∩ₘ F) ⊆ₘ r) (right : (fstM q ∩ₘ F) ⊆ₘ r)
    (cross : CrossAbove (fun x y c => rank x y = c) d r (fstM p) (fstM q)) :
    Clear K P Q ∧ High K P Q := by
  have root : ∀ i, idx i ∈ₘ r ↔ i ∈ P.coords ∩ Q.coords := by
    intro i
    rw [← eq,mem_interM,coord_iff hi rp,coord_iff hi rq]
    rfl
  constructor
  · intro i h j k ne z hz hF
    have inside := covers i j ((root i).mpr h) ((root j).mpr k) ne z hF
    apply (root z).mp
    rcases hz with l|l
    · exact left _ (mem_interM.mpr ⟨(coord_iff hi rp z).mpr l,inside⟩)
    · exact right _ (mem_interM.mpr ⟨(coord_iff hi rq z).mpr l,inside⟩)
  · intro i h j k u hu
    obtain ⟨c,_,hc,hd⟩ := cross (idx i) (mem_sdiffM.mpr
      ⟨(coord_iff hi rp i).mpr h.1,fun t => h.2 ((root i).mp t).2⟩)
      (idx j) (mem_sdiffM.mpr ⟨(coord_iff hi rq j).mpr k.1,fun t => k.2 ((root j).mp t).1⟩)
    rw [pair] at hc
    rw [← hc] at hd
    exact (Level.le_iff _ _).mpr (subM_trans (bound u ((root u).mpr hu))
      ((K.pair i j).ordinal.1 _ hd))
#print axioms clear_high
end E949
