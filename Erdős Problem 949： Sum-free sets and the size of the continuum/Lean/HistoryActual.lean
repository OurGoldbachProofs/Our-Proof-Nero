import HistoryFamilyHit
import DoubleMirror
import DoubleClosed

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
theorem read_actual {κ : M} (ki : Set.range idx = members κ)
    (ho : ∀ a, IsOrdinalM (ord a))
    (support : ∀ u, u ∈ₘ E → Supported (P u).coords (v u)) :
    ReadGroup K idx ord E (fun x => fstM (f x)) g.ht (closed κ g.dcl) g.pair
      (fine hf he g.dcompare g.dcl defMark g.dpair g.dht
        (maximum (fun x => fstM (f x)) g.dht) (ratSetM F)) P v := by
  have member : ∀ a, idx a ∈ₘ κ := fun a =>
    (Set.ext_iff.mp ki _).mp ⟨a,rfl⟩
  refine ⟨valid,support,?_,ht,ho,pr,?_,fun a b => (lo a b).mp,?_,
    fine_aligned F wf hi hf he g K lo ht pr cl pos rep valid bij vec⟩
  · intro x hx a
    have coord := Set.ext_iff.mp (rep x hx).2.1 (idx a)
    constructor
    · intro ha
      exact coord.mpr ⟨a,ha,rfl⟩
    · intro ha
      obtain ⟨b,hb,eq⟩ := coord.mp ha
      exact hi eq ▸ hb
  · intro a b ab
    exact le_of_not_gt (fun h => mem_irreflM _ (ab _ ((lo b a).mpr h)))
  · intro J _ a b ha hb ne c hc
    exact (mem_closed_full κ g.dcl).mpr (Or.inr ⟨idx a,idx b,ha,hb,member c,member a,
      member b,fun e => ne (hi e),(cl a b c).mpr hc⟩)

#print axioms read_actual
end E949.Double
