import PrepLists
import EncDef
open FirstOrder FirstOrder.Language Erdos1127 E949.Enc
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Lists
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem lower_bound (P Q : ForcingPoset M) (closed : IsKappaClosedM Q (succCardM (omegaM M)))
    {F : M} (hf : IsFuncM F (omegaM M) (ranM F))
    (mem : ∀ n, n ∈ₘ omegaM M → (F ⬝ₘ n) ∈ₘ (prodPoset P Q).P)
    (step : ∀ n, n ∈ₘ omegaM M → ple Q (sndM (F ⬝ₘ succOrdM n)) (sndM (F ⬝ₘ n))) :
    ∃ u, u ∈ₘ Q.P ∧ (∀ n, n ∈ₘ omegaM M → ple Q u (sndM (F ⬝ₘ n))) ∧
      CardLeM (ranM F) (omegaM M) := by
  let b := fun n => sndM (F ⬝ₘ n)
  have db : DefFn1 M b := (DefFn2.fix_left defFn2_appM F).comp defFn1_sndM
  have hb : ∀ n, n ∈ₘ omegaM M → b n ∈ₘ Q.P := by
    intro n hn
    obtain ⟨p,_,q,hq,h⟩ := mem_prodM.mp (mem n hn)
    unfold b
    rw [h,sndM_opairM]
    exact hq
  have pred : Def1 M (fun n => ∀ a, a ∈ₘ n → ple Q (b n) (b a)) :=
    all_def ((comp₂ Def2.mem defFn1_sndM defFn1_fstM).imp
      (comp₂ (def2_ple Q) (defFn1_fstM.comp db) (defFn1_sndM.comp db)))
  have decreasing := omegaM_ind pred
    (fun a ha => (notMem_emptyM a ha).elim)
    (fun n hn ih a ha => by
      rcases mem_succOrdM.mp ha with rfl|h
      · exact step _ hn
      · exact ple_trans Q (step n hn) (ih a h))
  obtain ⟨u,hu,lower⟩ := closed.2 _ _ omegaM_isOrdinal
    (succCardM_spec omegaM_isCardinal).2.2.1 (isFuncM_mkFuncM db hb) (by
      intro a n ha hn han
      rw [appM_mkFuncM db hb ha,appM_mkFuncM db hb hn]
      exact decreasing n hn a han)
  refine ⟨u,hu,?_,cardLeM_of_surj hf ?_⟩
  · intro n hn
    have le := lower n hn
    rw [appM_mkFuncM db hb hn] at le
    exact le
  · intro z hz
    exact (CHStage.range_iff hf).mp hz

#print axioms lower_bound
end E949.Prep.Lists
