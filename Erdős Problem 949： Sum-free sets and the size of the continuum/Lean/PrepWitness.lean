import BadName
import EncDef

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.Enc
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

def Witness (P : ForcingPoset M) (i : M) (τ σ : PName P) (p : M) : Prop :=
  ∃ a b, chosen P τ p a ∧ chosen P σ p b ∧
    ∀ x, x ∈ₘ fstM a → ∀ y, y ∈ₘ b → x ≠ y ∧
      opairM (opairM x y) (sndM a) ∈ₘ (sndM p ⬝ₘ i)

theorem witness_def (P : ForcingPoset M) (i : M) (τ σ : PName P) :
    Def1 M (Witness P i τ σ) := by
  have f := defFn1_fstM (M := M)
  have s := defFn1_sndM (M := M)
  unfold Witness
  apply ex_def
  apply ex_def
  apply (comp₂ (defChosen P τ) (f.comp f) (f.comp s)).and
  apply (comp₂ (defChosen P σ) (f.comp f) s).and
  apply all_def
  apply (comp₂ Def2.mem s (f.comp (f.comp (s.comp f)))).imp
  apply all_def
  apply (comp₂ Def2.mem s (f.comp (f.comp s))).imp
  apply ((f.comp s).eq_fn s).not.and
  have a := f.comp (f.comp (f.comp s))
  have p := f.comp (f.comp (f.comp f))
  exact comp₂ Def2.mem (((f.comp s).comp2 s defFn2_opairM).comp2 (a.comp s) defFn2_opairM)
    ((p.comp s).comp (DefFn2.fix_right defFn2_appM i))

#print axioms witness_def
end E949.Prep
