import EncodedCCC
import EncColorFamily
import EncColorMirror
import EncMain
import EncRatExact

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Enc
open E949.External Colors
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
    {ι : Type} (F : CompleteOrderedFieldM M)
    (wf : WellFounded (L_ZFC.Mem (M := M)))
    {κ A V : M} (hk : IsInfCardinalM κ)
    (g : FrameInputs M) (data : Data ι (Level M)) {idx : ι → M}
    (hi : Function.Injective idx) (ki : Set.range idx = members κ)
    (ht : ∀ i, g.ht (idx i) = (data.ht i).val)
    (pr : ∀ i j, g.pair (idx i) (idx j) = (data.pair i j).val)
    (cl : ∀ i j k, g.cl (idx i) (idx j) (idx k) ↔ k ∈ data.closure i j)
    (pos : ∀ i, ⊥ < data.ht i)
    (reg : IsRegularCardM (succCardM (omegaM M)))
    (strong : Prep.Strong κ (fun a b c => g.pair a b = c))
    (forbidden : M → M)
    (covers : ∀ r, IsFiniteM r → ∀ i j, idx i ∈ₘ r → idx j ∈ₘ r → i ≠ j →
      ∀ z ∈ data.closure i j, idx z ∈ₘ forbidden r)
    (sf : ∀ r, IsFiniteM r → CardLeM (forbidden r) (omegaM M))

include wf hk hi ki ht pr cl pos reg strong covers sf

theorem main_cc (R : RealizesPieces idx (rat F) data A) (H : Family A V) :
    IsKappaCCM H.poset (succCardM (omegaM M)) := by
  obtain ⟨enum,he,bij,pulls⟩ := enumerate_pieces F wf R hi ki hk
  refine encoded_cc wf hi (rat_inj F) (fun i => (Set.ext_iff.mp ki _).mp ⟨i,rfl⟩)
    R H reg strong pr forbidden (fun r => palette r (omegaPalette F))
    (paint he g.dcompare g.dcl (ratSetM F)) covers sf
    (fun _ fr => palette_small fr (omegaPalette_countable F wf))
    (fun _ _ => paint_def _ _ _ _ _)
    (fun _ fr p hp _ _ => paint_mem _ _ _ fr (R.finite p hp) (pulls p hp)) ?_
  intro p q hp hq P Q rep seq valid valid' r eq same
  obtain ⟨_,_,a,b,_,_,mirror⟩ := paint_mirror F wf hi he g data (ord := Level.val)
    (fun _ _ => Iff.rfl) ht pr cl pos rep seq valid.1 valid'.1 (bij p hp) (bij q hq)
    (show (fstM p ∩ₘ fstM q) ⊆ₘ r from eq ▸ subM_refl _) same
  exact ⟨_,_,mirror⟩

#print axioms main_cc
end E949.Enc
