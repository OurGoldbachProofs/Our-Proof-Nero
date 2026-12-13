import BadName
import PrepMasterResponse
import PrepMorassCode
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open E949.Enc
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
    (ℙ : ForcingPoset M) (τ : PName ℙ) (κ d : M)

def BadPair (t : M) : Prop :=
  ∃ i B j C : M, i ∈ₘ succCardM (omegaM M) ∧ j ∈ₘ succCardM (omegaM M) ∧
    B ⊆ₘ κ ∧ C ⊆ₘ κ ∧ (∃ a, a ∈ₘ B) ∧ (∃ a, a ∈ₘ C) ∧
    chosen ℙ τ t (opairM i B) ∧ chosen ℙ τ t (opairM j C) ∧
    ∀ a, a ∈ₘ B → ∀ b, b ∈ₘ C → a ≠ b ∧ edge (edgeCode (fstM t)) a b (succOrdM d)

theorem defBadPair : Def1 M (BadPair ℙ τ κ d) := by
  have x := defFn1_fstM (M := M)
  have y := defFn1_sndM (M := M)
  have xx := x.comp x
  have xxx := xx.comp x
  have t := xxx.comp x
  have i := xxx.comp y
  have B := xx.comp y
  have j := x.comp y
  have C := y
  have small := Def1.of_def2_right κ def2_subM
  have ne : Def1 M (fun B => ∃ a, a ∈ₘ B) := Def1.ex_of_def2 Def2.mem.swap
  have idx := Def1.mem_const (succCardM (omegaM M))
  unfold BadPair edge
  apply ex_def
  apply ex_def
  apply ex_def
  apply ex_def
  apply (Def1.comp_fn i idx).and
  apply (Def1.comp_fn j idx).and
  apply (Def1.comp_fn B small).and
  apply (Def1.comp_fn C small).and
  apply (Def1.comp_fn B ne).and
  apply (Def1.comp_fn C ne).and
  apply (comp₂ (defChosen ℙ τ) t (i.comp2 B defFn2_opairM)).and
  apply (comp₂ (defChosen ℙ τ) t (j.comp2 C defFn2_opairM)).and
  apply all_def
  apply (comp₂ Def2.mem y (x.comp B)).imp
  apply all_def
  apply (comp₂ Def2.mem y (xx.comp C)).imp
  exact (comp₂ Def2.eq j y).not.and
    (comp₂ Def2.mem ((j.comp2 y defFn2_opairM).comp (DefFn2.fix_right defFn2_opairM (succOrdM d)))
      (((xx.comp t).comp x).comp defEdge))

#print axioms defBadPair
end E949.Prep.Code
