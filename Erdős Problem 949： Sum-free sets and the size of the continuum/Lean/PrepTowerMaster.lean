import LayerClosure949
import PrepMasterUse
import PrepMasterGeneral

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.PrepTower
open E949.Prep

theorem Tower.masters {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC] [Countable M]
    (wf : WellFounded (L_ZFC.Mem (M := M))) {F : M} (t : Tower F) :
    Lists.Master (Code.poset (κ F)) (Layer.slicePoset (κ F ×ₘ κ F) (seq_regular F)) ∧
    Code.StrongMaster (κ F) (Layer.slicePoset (κ F ×ₘ κ F) (seq_regular F)) := by
  have gm := Code.general_master wf _ (tower_uncountable t) (layer_closed t (κ F ×ₘ κ F))
  exact ⟨gm.lists,gm.strong⟩

#print axioms Tower.masters
end E949.PrepTower
