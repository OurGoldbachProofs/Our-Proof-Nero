import DoublePairing
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949

theorem Prep.Output.conclusion {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC] [Countable M]
    {κ : M} {height b low : M → M} {rank : M → M → M}
    {cover : M → M → M → Prop}
    (out : Prep.Output κ height b low rank cover)
    (wf : WellFounded (L_ZFC.Mem (M := M))) :
    Consistent (insert sentence949.not ZFC) :=
  out.negative (realFieldM M) wf (out.pairing (realFieldM M) wf)

def PreparedModel : Prop :=
  ∃ (M : Type) (_ : L_ZFC.Structure M) (_ : M ⊨ ZFC), Countable M ∧
    WellFounded (L_ZFC.Mem (M := M)) ∧
    ∃ κ : M, ∃ height b low rank cover, Prep.Output κ height b low rank cover

theorem independence_of_preparation (prepared : PreparedModel) : Independence949 := by
  intro con
  obtain ⟨M,inst,hz,hc,wf,κ,height,b,low,rank,cover,out⟩ := prepared
  exact ⟨CH.positive con,out.conclusion wf⟩
#print axioms Prep.Output.conclusion
#print axioms independence_of_preparation
end E949


