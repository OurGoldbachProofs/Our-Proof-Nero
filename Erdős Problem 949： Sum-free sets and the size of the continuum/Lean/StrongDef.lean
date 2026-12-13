import BadName
import PrepMorassCode
import EncDef

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.Enc
open scoped FirstOrder

namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
    (ℙ : ForcingPoset M) (τ : PName ℙ) (κ : M)

def Block (X q : M) : Prop :=
  ∃ i B : M, i ∈ₘ succCardM (omegaM M) ∧ B ⊆ₘ κ ∧ (∃ a : M, a ∈ₘ B) ∧
    B ⊆ₘ vertCode (fstM q) ∧ (∀ a : M, a ∈ₘ B → ¬ a ∈ₘ X) ∧
    chosen ℙ τ q (opairM i B)

theorem defBlock : Def2 M (Block ℙ τ κ) := by
  apply curry₂
  unfold Block
  apply ex_def
  apply ex_def
  have pair := (defFn1_fstM (M := M)).comp defFn1_fstM
  have hx := pair.comp defFn1_fstM
  have hq := pair.comp defFn1_sndM
  have hi := (defFn1_fstM (M := M)).comp defFn1_sndM
  have hb := defFn1_sndM (M := M)
  have avoid : Def2 M (fun B X => ∀ a : M, a ∈ₘ B → ¬ a ∈ₘ X) :=
    Def2.all_of_def3 ((Def3.of_def2_02 Def2.mem.swap).imp
      (Def3.of_def2_12 Def2.mem.swap).not)
  exact (Def1.comp_fn hi (Def1.mem_const (succCardM (omegaM M)))).and
    ((Def1.comp_fn hb (Def1.of_def2_right κ def2_subM)).and
      ((Def1.comp_fn hb (Def1.ex_of_def2 Def2.mem.swap)).and
        ((comp₂ def2_subM hb ((hq.comp defFn1_fstM).comp defVert)).and
          ((comp₂ avoid hb hx).and
            (comp₂ (defChosen ℙ τ) hq (hi.comp2 hb defFn2_opairM))))))

#print axioms defBlock
end E949.Prep.Code
