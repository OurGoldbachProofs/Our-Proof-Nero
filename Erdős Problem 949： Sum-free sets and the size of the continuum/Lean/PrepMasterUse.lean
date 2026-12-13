import PrepLists
import PrepMasterSpec
import PrepMasterSucc
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

variable {κ : M} {Q : ForcingPoset M}

theorem GeneralMaster.strong (h : GeneralMaster κ Q) : StrongMaster κ Q := by
  intro d hd R dr mono p hp
  obtain ⟨u,D,X,_,le,_,_,_,small,respond⟩ := h ⟨d,hd⟩ (fun _ W q => R W q)
    (Def3.of_def2_12 dr) (fun _ => mono) p hp
  refine ⟨u,X,le,small,?_⟩
  intro q hq accept
  obtain ⟨s,W,t,_,hs,tq,ts,cross⟩ := respond q hq _ mem_omegaM_zero accept
  exact ⟨s,W,t,hs,tq,ts,cross⟩

theorem GeneralMaster.lists (h : GeneralMaster κ Q) : Lists.Master (poset κ) Q := by
  intro R dr p hp
  obtain ⟨u,D,X,hu,le,sub,small,below,_,respond⟩ := h ⊥ (fun n _ q => R n q)
    (Def3.of_def2_02 dr) (fun _ _ _ _ _ a => a) p hp
  refine ⟨u,D,hu,le,sub,small,below,?_⟩
  intro q _ hq n hn accept
  obtain ⟨s,_,t,mem,hs,tq,ts,_⟩ := respond q hq n hn accept
  exact ⟨s,mem,hs,t,ple_mem_left _ tq,tq,ts⟩

#print axioms GeneralMaster.strong
#print axioms GeneralMaster.lists
end E949.Prep.Code

