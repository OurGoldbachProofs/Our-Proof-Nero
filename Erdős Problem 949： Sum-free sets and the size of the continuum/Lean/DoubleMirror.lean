import EncColorMirror
import DoubleActual
import DoubleRoot
import DoubleRanks
import DoubleSend

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open E949.External E949.Restriction E949.Enc E949.Enc.Colors
open scoped FirstOrder
namespace E949.Double
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC] {ι α : Type} [LinearOrder α] [OrderBot α]
    (F : CompleteOrderedFieldM M) (wf : WellFounded (L_ZFC.Mem (M := M)))
    {idx : ι → M} (hi : Function.Injective idx)
    {f enum : M → M} (hf : DefFn1 M f) (he : DefFn1 M enum)
    (g : FrameInputs M) (K : Data ι α) {ord : α → M}
    (lo : ∀ i j, ord i ∈ₘ ord j ↔ i < j)
    (ht : ∀ i, g.ht (idx i) = ord (K.ht i))
    (pr : ∀ i j, g.pair (idx i) (idx j) = ord (K.pair i j))
    (cl : ∀ i j k, g.cl (idx i) (idx j) (idx k) ↔ k ∈ K.closure i j)
    (pos : ∀ i, ⊥ < K.ht i)
    {E : M} {P : M → Piece ι} {v : M → ι → ℚ}
    (rep : ∀ u, u ∈ₘ E → RepPiece idx (rat F) (f u) (P u))
    (valid : ∀ u, u ∈ₘ E → Valid K (P u))
    (bij : ∀ u, u ∈ₘ E → IsBijM (enum (f u)) (length (f u)) (fstM (f u)))
    (vec : ∀ u, u ∈ₘ E → ∃ x : ι →₀ ℚ, encode idx (rat F) x = u ∧ ⇑x = v u)

include wf hi lo ht pr cl pos rep valid bij vec
theorem coarse_mirror :
    ∀ u w, u ∈ₘ E → w ∈ₘ E → ∀ R r s, fstM (f u) ∩ₘ fstM (f w) = R →
      coarse hf he g.dcompare g.dcl defMark (ratSetM F) R r u =
        coarse hf he g.dcompare g.dcl defMark (ratSetM F) R s w →
      ∃ a send, Mirror K (P u) (P w) a send ∧
        send (pull Subtype.val (v u)) = pull Subtype.val (v w) ∧
        ∀ i : ↥(P u).coords, (idx i.val ∈ₘ r ↔ idx (a i).val ∈ₘ s) ∧
          (idx i.val = mark r u ↔ idx (a i).val = mark s w) := by
  intro u w hu hw R r s root eq
  obtain ⟨x,hx,ex⟩ := vec u hu
  obtain ⟨y,hy,ey⟩ := vec w hw
  obtain ⟨k,e,a,b,ha,hb,m⟩ := paint_mirror F wf hi he g K lo ht pr cl pos
    (rep u hu) (rep w hw) (valid u hu).1 (valid w hw).1 (bij u hu) (bij w hw)
    (r := R) (by rw [root]; exact subM_refl _) (opairM_inj eq).1
  refine ⟨_,_,m,?_,mirror_positions hf he g.dcompare g.dcl defMark
    (rep u hu).finite eq (P := P u) (Q := P w) e a b ha hb⟩
  rw [← ex,← ey]
  exact coarse_send F hi hf he g.dcompare g.dcl defMark hx hy eq
    (P := P u) (Q := P w) e a b ha hb

theorem fine_aligned :
    ∀ u w, u ∈ₘ E → w ∈ₘ E → ∀ J, IsFiniteM J → fstM (f u) ∩ₘ fstM (f w) = J →
      fine hf he g.dcompare g.dcl defMark g.dpair g.dht
        (maximum (fun x => fstM (f x)) g.dht) (ratSetM F) J u =
      fine hf he g.dcompare g.dcl defMark g.dpair g.dht
        (maximum (fun x => fstM (f x)) g.dht) (ratSetM F) J w →
      ∃ a send, Mirror K (P u) (P w) a send ∧
        (∀ i : ↥(P u).coords, K.ht i.val = K.ht (a i).val) ∧
        send (pull Subtype.val (v u)) = pull Subtype.val (v w) := by
  intro u w hu hw J _ root eq
  obtain ⟨x,hx,ex⟩ := vec u hu
  obtain ⟨y,hy,ey⟩ := vec w hw
  have ec := (opairM_inj eq).1
  obtain ⟨k,e,a,b,ha,hb,m⟩ := paint_mirror F wf hi he g K lo ht pr cl pos
    (rep u hu) (rep w hw) (valid u hu).1 (valid w hw).1 (bij u hu) (bij w hw)
    (r := J) (by rw [root]; exact subM_refl _) (opairM_inj ec).1
  refine ⟨_,_,m,?_,?_⟩
  · exact (fine_ranks hf he g.dcompare g.dcl defMark g.dpair g.dht _
      (idx := idx) (ord := ord) (K := K) (P := P u) (Q := P w) eq lo ht pr e a b ha hb).1
  · rw [← ex,← ey]
    exact coarse_send F hi hf he g.dcompare g.dcl defMark hx hy ec
      (P := P u) (Q := P w) e a b ha hb

#print axioms coarse_mirror
#print axioms fine_aligned
end E949.Double
