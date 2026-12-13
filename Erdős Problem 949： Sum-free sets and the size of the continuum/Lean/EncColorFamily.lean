import EncSyntaxPull
import EncPaletteCount
import EncColorRoot
import EncRealize
import EncColorCompare

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949.Enc.Colors
open E949.External
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
    {ι α : Type} [LinearOrder α] [OrderBot α]
    (F : CompleteOrderedFieldM M) (wf : WellFounded (L_ZFC.Mem (M := M)))
    {K A : M} {idx : ι → M} {data : Data ι α}

include wf in
theorem enumerate_pieces (R : RealizesPieces idx (rat F) data A)
    (hi : Function.Injective idx) (ki : Set.range idx = members K)
    (hk : IsInfCardinalM K) :
    ∃ enum : M → M, DefFn1 M enum ∧
      (∀ p, p ∈ₘ A → IsBijM (enum p) (length p) (fstM p)) ∧
      ∀ p, p ∈ₘ A → pullSpec (length p) (enum p) (ratSetM F) (sndM p) ∈ₘ omegaPalette F := by
  have sub := R.bounded (B := K) (fun i => (Set.ext_iff.mp ki _).mp ⟨i,rfl⟩)
  obtain ⟨enum,he,bij⟩ := choose_enum A K defFn1_fstM R.finite sub
  refine ⟨enum,he,bij,?_⟩
  intro p hp
  apply pullSpec_palette F wf hk (sub p hp) (R.finite p hp) _ (bij p hp)
  obtain ⟨P,hP,valid⟩ := (R.codes p).mp hp
  obtain ⟨E,S,_,gen,rep⟩ := syntax_code F wf data hi ki hk valid.1 valid.2.1
  rw [rep_piece_eq F hP rep,fstM_opairM,sndM_opairM]
  exact gen

#print axioms enumerate_pieces
end E949.Enc.Colors
