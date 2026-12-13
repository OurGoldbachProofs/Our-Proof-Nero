import StrongMerge
import StrongDecide
import StrongFinite
import StrongRealize
import PrepMorassDense
import PrepMorassGeneric

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem no_empty_edge {i j c : M} : ¬ edge (edgeCode (emptyM M)) i j c := by
  have no : ¬ ∃ b a : M, emptyM M = opairM a b := by
    rintro ⟨b,a,h⟩
    have mem : pairM a b ∈ₘ opairM a b := mem_pairM.mpr (Or.inr rfl)
    rw [← h] at mem
    exact notMem_emptyM _ mem
  have h : sndM (emptyM M) = emptyM M := by unfold sndM; exact dite_eq_right no
  unfold edge edgeCode
  simp only [h]
  exact notMem_emptyM _

variable [Countable M] (κ : M) (Q : ForcingPoset M) {G : Set M}
    (hG : IsGenericFilter (prodPoset (poset κ) Q) G)
local notation "ℙ" => prodPoset (poset κ) Q
local notation "ι" => embedG ℙ hG

theorem generic_strong (wf : WellFounded (L_ZFC.Mem (M := M)))
    (master : StrongMaster κ Q)
    (hω : ι (succCardM (omegaM M)) = succCardM (omegaM (ForcingExt ℙ hG)))
    (g : ForcingExt ℙ hG → ForcingExt ℙ hG → ForcingExt ℙ hG)
    (symm : ∀ x y, g x y = g y x)
    (reads : ∀ p q, opairM p q ∈ G → Valid κ p →
      ∀ i j c, edge (edgeCode p) i j c → g (ι i) (ι j) = ι c) :
    Strong (ι κ) (fun x y c => g x y = c) := by
  intro d hd f
  rw [← hω] at hd
  obtain ⟨d,bound,rfl⟩ := (mem_embedG_iff ℙ hG _ _).mp hd
  refine Quotient.inductionOn f fun τ => ?_
  intro hf hfin hdis
  have available : ∀ p ∈ G, ∀ X, CardLeM X (omegaM M) →
      ∃ q, ple ℙ q p ∧ Block ℙ τ κ X q := by
    intro p hp X small
    obtain ⟨q,hq,qp,i,hi,B,hB,ne,out,ch⟩ :=
      strong_decide ℙ hG τ κ hω hf hfin hdis small hp
    obtain ⟨r,rq,vs⟩ := strong_finite (Q := Q) (vertex_dense wf) (hG.sub_P q hq) hB
    exact ⟨r,ple_trans ℙ rq qp,i,B,hi,(mem_finSubM.mp hB).1,ne,vs,out,forcesMem_le ℙ rq ch⟩
  obtain ⟨t,ht,bad⟩ := master_pair hG τ master d bound available
  refine strong_realize ℙ hG τ κ d g hω hf bound symm ht bad ?_
  intro i j c he
  obtain ⟨p,hp,q,_,rfl⟩ := mem_prodM.mp (hG.sub_P _ ht)
  rw [fstM_opairM] at he
  rcases mem_poset.mp hp with rfl|vp
  · exact (no_empty_edge he).elim
  exact reads p q ht vp i j c he

#print axioms generic_strong
end E949.Prep.Code

