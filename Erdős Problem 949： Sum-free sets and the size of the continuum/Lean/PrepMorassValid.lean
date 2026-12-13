import PrepMorassRep
import EncDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.Enc
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

noncomputable def universeM (κ : M) : M :=
  let L := succCardM (omegaM M)
  let N := powersetM κ ×ₘ L
  powersetM N ×ₘ (N ×ₘ (powersetM κ ×ₘ (powersetM N ×ₘ powersetM ((κ ×ₘ κ) ×ₘ L))))

def laws (n : M) : Prop :=
  ∀ a, a ∈ₘ n → emptyM M ∈ₘ sndM a ∧
    ∀ b, b ∈ₘ n →
      (fstM a ⊆ₘ fstM b → sndM a ⊆ₘ sndM b ∧
        (¬ fstM b ⊆ₘ fstM a → sndM a ∈ₘ sndM b)) ∧
      (sndM b ∈ₘ sndM a → ∃ z, z ∈ₘ n ∧ fstM z ⊆ₘ fstM a ∧
        ¬ fstM a ⊆ₘ fstM z ∧ (fstM a ∩ₘ fstM b) ⊆ₘ fstM z)

def pattern (p : M) : Prop :=
  topCode p ∈ₘ nodeCode p ∧
  (∀ a, a ∈ₘ nodeCode p → fstM a ⊆ₘ fstM (topCode p)) ∧
  vertCode p ⊆ₘ fstM (topCode p) ∧ sideCode p ⊆ₘ nodeCode p ∧
  CardLeM (nodeCode p) (omegaM M) ∧ CardLeM (fstM (topCode p)) (omegaM M) ∧
  IsFiniteM (vertCode p) ∧ IsFiniteM (sideCode p)

def paint (p : M) : Prop :=
  IsFuncM (edgeCode p) (domM (edgeCode p)) (succCardM (omegaM M)) ∧
  (∀ i j, opairM i j ∈ₘ domM (edgeCode p) ↔
    i ∈ₘ vertCode p ∧ j ∈ₘ vertCode p ∧ ¬ i = j) ∧
  ∀ a, a ∈ₘ edgeCode p →
    opairM (opairM (sndM (fstM a)) (fstM (fstM a))) (sndM a) ∈ₘ edgeCode p ∧
    sndM a ∈ₘ sndM (topCode p) ∧
    ∀ b, b ∈ₘ sideCode p → fstM (fstM a) ∈ₘ fstM b → sndM (fstM a) ∈ₘ fstM b →
       sndM a ∈ₘ sndM b

def Valid (κ p : M) : Prop := p ∈ₘ universeM κ ∧ pattern p ∧ laws (nodeCode p) ∧ paint p
theorem Valid.mem_universe {κ p : M} (h : Valid κ p) : p ∈ₘ universeM κ := h.1

theorem laws_def : Def1 M laws := by
  unfold laws
  apply all_def
  have x := defFn1_fstM (M := M)
  have y := defFn1_sndM (M := M)
  apply (comp₂ Def2.mem y x).imp
  apply (Def1.comp_fn (y.comp y) (Def1.const_mem (emptyM M))).and
  apply all_def
  have a := x.comp y
  have n := x.comp x
  have u := a.comp x
  have v := y.comp x
  have i := a.comp y
  have j := y.comp y
  apply (comp₂ Def2.mem y n).imp
  apply ((comp₂ def2_subM u v).imp ((comp₂ def2_subM i j).and
    ((comp₂ def2_subM v u).not.imp (comp₂ Def2.mem i j)))).and
  apply (comp₂ Def2.mem j i).imp
  apply ex_def
  have z := y.comp x
  exact (comp₂ Def2.mem y (x.comp n)).and ((comp₂ def2_subM z (x.comp u)).and
    ((comp₂ def2_subM (x.comp u) z).not.and
      (comp₂ def2_subM ((x.comp u).comp2 (x.comp v) defFn2_interM) z)))

theorem pattern_def : Def1 M pattern := by
  have t := (defTop (M := M)).comp defFn1_fstM
  unfold pattern
  apply (comp₂ Def2.mem defTop defNode).and
  apply Def1.and
  · apply all_def
    exact (comp₂ Def2.mem defFn1_sndM (defFn1_fstM.comp defNode)).imp
      (comp₂ def2_subM (defFn1_sndM.comp defFn1_fstM) (defFn1_fstM.comp t))
  · have small := Def1.of_def2_right (omegaM M) def2_cardLeM
    exact (comp₂ def2_subM defVert t).and ((comp₂ def2_subM defSide defNode).and
      ((Def1.comp_fn defNode small).and ((Def1.comp_fn t small).and
        ((Def1.comp_fn defVert def1_isFiniteM).and (Def1.comp_fn defSide def1_isFiniteM)))))

theorem paint_def : Def1 M paint := by
  have x := defFn1_fstM (M := M)
  have y := defFn1_sndM (M := M)
  have e := defEdge (M := M)
  have d := e.comp defFn1_domM
  unfold paint
  apply (comp₃ def3_isFuncM e d (DefFn1.const (succCardM (omegaM M)))).and
  apply Def1.and
  · apply all_def
    apply all_def
    have a := x.comp y
    have v := (x.comp x).comp defVert
    exact (comp₂ Def2.mem (a.comp2 y defFn2_opairM) ((x.comp x).comp d)).iff
      ((comp₂ Def2.mem a v).and ((comp₂ Def2.mem y v).and (comp₂ Def2.eq a y).not))
  · apply all_def
    have i := (y.comp x).comp x
    have j := (y.comp x).comp y
    have c := y.comp y
    apply (comp₂ Def2.mem y (x.comp e)).imp
    apply (comp₂ Def2.mem ((j.comp2 i defFn2_opairM).comp2 c defFn2_opairM) (x.comp e)).and
    apply (comp₂ Def2.mem c ((x.comp defTop).comp y)).and
    apply all_def
    have b := y.comp x
    exact (comp₂ Def2.mem y ((x.comp x).comp defSide)).imp
      ((comp₂ Def2.mem (x.comp i) b).imp ((comp₂ Def2.mem (x.comp j) b).imp
        (comp₂ Def2.mem (x.comp c) (y.comp y))))

theorem valid_def (κ : M) : Def1 M (Valid κ) :=
  (Def1.mem_const (universeM κ)).and (pattern_def.and ((Def1.comp_fn defNode laws_def).and paint_def))

noncomputable def conditions (κ : M) := sepM (universeM κ) (valid_def κ)
theorem mem_conditions {κ p : M} : p ∈ₘ conditions κ ↔ Valid κ p :=
  (mem_sepM (valid_def κ)).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩
#print axioms valid_def
end E949.Prep.Code
