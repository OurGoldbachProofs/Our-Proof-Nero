import Masters949
import PrepTowerMaster

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949

/-- The preparatory product over a countable well-founded model of ZFC. -/
theorem prepared : PreparedModel := by
  obtain ⟨M,st,hz,hc,wf,_,F,t,G,hG⟩ := preparation_generic
  obtain ⟨lists,edges⟩ := t.masters wf
  exact prepared_from_masters wf t hG lists edges

/-- Relative consistency of a counterexample to Erdős problem 949. -/
theorem negative (con : Consistent ZFC) : Consistent (insert sentence949.not ZFC) :=
  (independence_of_preparation prepared con).2

/-- Relative consistency of both answers to Erdős problem 949. -/
theorem erdos949 : Consistent ZFC →
    Consistent (insert sentence949 ZFC) ∧ Consistent (insert sentence949.not ZFC) :=
  fun con => ⟨CH.positive con,negative con⟩

theorem independence949 : Independence949 := erdos949
#print axioms prepared
#print axioms CH.positive
#print axioms negative
#print axioms erdos949
#print axioms independence949
end E949
