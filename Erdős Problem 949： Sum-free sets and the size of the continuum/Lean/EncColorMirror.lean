import EncColorBridge
import EncColorCompare
import EncMirror
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open E949.External E949.Restriction
open scoped FirstOrder
namespace E949.Enc.Colors
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC] {ι α : Type} [LinearOrder α] [OrderBot α]
  (F : CompleteOrderedFieldM M) (wf : WellFounded (L_ZFC.Mem (M := M)))
  {idx : ι → M} (hi : Function.Injective idx)
  {p q r : M} {P Q : Piece ι} {enum : M → M} (he : DefFn1 M enum)
include hi wf in
theorem paint_mirror (g : FrameInputs M) (data : Data ι α) {ord : α → M}
    (lo : ∀ i j, ord i ∈ₘ ord j ↔ i < j)
    (ht : ∀ i, g.ht (idx i) = ord (data.ht i))
    (pr : ∀ i j, g.pair (idx i) (idx j) = ord (data.pair i j))
    (cl : ∀ i j k, g.cl (idx i) (idx j) (idx k) ↔ k ∈ data.closure i j)
    (pos : ∀ i, ⊥ < data.ht i)
    (rep : RepPiece idx (rat F) p P) (seq : RepPiece idx (rat F) q Q)
    (car : Carried P.coords P.spectrum) (car' : Carried Q.coords Q.spectrum)
    (hp : IsBijM (enum p) (length p) (fstM p)) (hq : IsBijM (enum q) (length q) (fstM q))
    (root : (fstM p ∩ₘ fstM q) ⊆ₘ r)
    (eq : paint he g.dcompare g.dcl (ratSetM F) r p = paint he g.dcompare g.dcl (ratSetM F) r q) :
    ∃ k : ℕ, ∃ e : Fin k ≃ members (length p), ∃ a : Fin k ≃ P.coords, ∃ b : Fin k ≃ Q.coords,
    (∀ j, (enum p ⬝ₘ enumIdx e j) = idx (a j).val) ∧
    (∀ j, (enum q ⬝ₘ enumIdx e j) = idx (b j).val) ∧
    Mirror data P Q (a.symm.trans b) (pull (a.symm.trans b).symm) := by
  obtain ⟨k,e,a,b,ha,hb,sp,fix,cmp,cls⟩ :=
    aligned_piece F wf hi he g.dcompare g.dcl rep seq car car' hp hq eq
  refine ⟨k,e,a,b,ha,hb,?_⟩
  have fixed : ∀ i, (a i).val ∈ Q.coords → (a i).val = (b i).val := by
    intro i hh
    exact fix i (root _ (mem_interM.mpr ⟨(Set.ext_iff.mp rep.2.1 _).mpr ⟨_,(a i).property,rfl⟩,
      (Set.ext_iff.mp seq.2.1 _).mpr ⟨_,hh,rfl⟩⟩))
  simp only [g.compare_iff data hi lo ht pr] at cmp
  simp only [cl] at cls

  refine mirror_of_compare data P Q a b pos ?_ cls sp fixed
  have aux : ∀ i j k, mirrorRel data i j k ↔
      (i = j ∧ data.ht i < data.ht k) ∨ (i ≠ j ∧ data.pair i j < data.ht k) := by
    intro i j k
    by_cases h : i=j <;> simp [mirrorRel,h]
  simp only [aux]
  exact cmp

#print axioms paint_mirror
end E949.Enc.Colors
