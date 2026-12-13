import PreparedConclusion
import WellFounded949
import PrepShapeMerge
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949
open Prep PrepTower

noncomputable def preparation {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC] (F : M) :=
  prodPoset (Code.poset (κ F)) (Layer.slicePoset ((κ F) ×ₘ (κ F)) (seq_regular F))

theorem preparation_generic :
    ∃ (M : Type) (_ : L_ZFC.Structure M) (_ : M ⊨ ZFC) (_ : Countable M),
      WellFounded (L_ZFC.Mem (M := M)) ∧ M ⊨ CH_sentence ∧
      ∃ F : M, Tower F ∧ ∃ G : Set M, IsGenericFilter (preparation F) G := by
  obtain ⟨M,st,hc,ne,hz,ch,wf⟩ := ground
  obtain ⟨F,t⟩ := exists_tower M
  obtain ⟨G,_,hG⟩ := exists_generic_filter (preparation F) (preparation F).one_mem
  exact ⟨M,st,hz,hc,wf,ch,F,t,G,hG⟩

theorem prepared_of_generic {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC] [Countable M]
    (wf : WellFounded (L_ZFC.Mem (M := M))) {F : M} {G : Set M}
    (hG : IsGenericFilter (preparation F) G)
    (out : ∃ height b low rank cover,
      Output (embedG _ hG (κ F)) height b low rank cover) : PreparedModel := by
  exact ⟨ForcingExt _ hG,inferInstance,inferInstance,inferInstance,extension_wf _ hG wf,
    embedG _ hG (κ F),out⟩
#print axioms preparation_generic
#print axioms prepared_of_generic
end E949
