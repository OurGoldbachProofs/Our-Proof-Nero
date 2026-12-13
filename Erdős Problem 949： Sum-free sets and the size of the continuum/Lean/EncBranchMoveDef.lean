import EncMoveRule
import EncBranchDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open E949.Restriction.Padding E949.Restriction E949.Ranked
open scoped FirstOrder Classical
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {α : Type} [LinearOrder α] [OrderBot α] {ord : α → M} {rat : ℚ → M}
variable {a b f l r : M} {X Y : Frame α}

set_option maxHeartbeats 1600000

theorem branchInjDef : Def3 M IsInjM := by
  apply curry₃
  have f := (defFn1_fstM (M := M)).comp defFn1_fstM
  have x := (defFn1_fstM (M := M)).comp defFn1_sndM
  unfold IsInjM
  refine (comp₃ def3_isFuncM f x defFn1_sndM).and ?_
  apply all_def
  refine (comp₂ Def2.mem defFn1_sndM (defFn1_fstM.comp x)).imp ?_
  apply all_def
  have t := (defFn1_fstM (M := M)).comp defFn1_fstM
  have i := (defFn1_fstM (M := M)).comp defFn1_sndM
  refine (comp₂ Def2.mem defFn1_sndM (t.comp x)).imp ?_
  exact (DefFn1.eq_fn ((t.comp f).comp2 i defFn2_appM)
    ((t.comp f).comp2 defFn1_sndM defFn2_appM)).imp (i.eq_fn defFn1_sndM)

theorem def_MoveM {V : M → M} (hv : DefFn1 M V) {add : M → M → M} (had : DefFn2 M add) :
    Def2 M (MoveM V add had) := by
  apply curry₂
  unfold MoveM oldUnion stepSum
  apply Def1.and
  · apply all_def
    have b := (defFn1_fstM (M := M)).comp defFn1_sndM
    exact (comp₂ Def2.mem defFn1_sndM (b.comp def_fSpec)).imp
      (comp₂ def2_subM (defFn1_sndM.comp defFn1_domM) (b.comp def_fCoord))
  apply ex_def
  apply ex_def
  have t := (defFn1_fstM (M := M)).comp defFn1_fstM
  have a := t.comp defFn1_fstM
  have b := t.comp defFn1_sndM
  have l := (defFn1_fstM (M := M)).comp defFn1_sndM
  have r := defFn1_sndM (M := M)
  have u := (l.comp2 (a.comp def_fSpec) moveSpec_def).comp2
    (r.comp2 (a.comp def_fSpec) moveSpec_def) defFn2_unionM
  refine (comp₃ branchInjDef l (a.comp def_fCoord) (b.comp def_fCoord)).and ?_
  refine (comp₃ branchInjDef r (a.comp def_fCoord) (b.comp def_fCoord)).and ?_
  refine (comp₃ def_BranchM a b l).and ((comp₃ def_BranchM a b r).and ?_)
  refine ((b.comp def_fCoord).eq_fn ((l.comp defFn1_ranM).comp2 (r.comp defFn1_ranM) defFn2_unionM)).and ?_
  refine ((def_CopyTableM False a b l r (DefFn1.const (emptyM M))).and ((b.comp def_fSpec).eq_fn u)).or ?_
  apply ex_def
  apply ex_def
  apply ex_def
  apply ex_def
  have v := t.comp t
  have p := (t.comp defFn1_fstM).comp defFn1_sndM
  have j := t.comp defFn1_sndM
  have w := r
  have sum := ((v.comp l).comp2 p moveVector_def).comp2 ((v.comp r).comp2 p moveVector_def) had
  refine (def_DangerM add had ((v.comp a).comp hv) (v.comp a) p j l).and ?_
  refine (((v.comp l).comp2 j defFn2_appM).eq_fn ((v.comp r).comp2 j defFn2_appM)).not.and ?_
  refine (def_CopyTableM True (v.comp a) (v.comp b) (v.comp l) (v.comp r)
    (((v.comp l).comp2 l moveSpec_def).comp def_moveActiveM)).and ?_
  refine (comp₂ Def2.mem w ((v.comp b).comp hv)).and ?_
  refine ((sum.comp2 w had).eq_fn (DefFn1.const (emptyM M))).and ?_
  exact ((v.comp b).comp def_fSpec).eq_fn ((v.comp u).comp2 (sum.comp2 w defFn2_pairM) defFn2_unionM)
#print axioms def_MoveM
end E949.Enc
