import EncBranch
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open E949.Restriction.Padding E949.Restriction E949.Ranked
open scoped FirstOrder Classical
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {α : Type} [LinearOrder α] [OrderBot α] {ord : α → M} {rat : ℚ → M}
variable {a b f l r : M} {X Y : Frame α}

private theorem def_proj {F G : M → M} (h : DefFn1 M G) (f : DefFn1 M F) :
    DefFn1 M (fun x => G (F x)) := f.comp h

private theorem def_ap {F G : M → M} {op : M → M → M} (h : DefFn2 M op)
    (f : DefFn1 M F) (g : DefFn1 M G) :
    DefFn1 M (fun x => op (F x) (G x)) := f.comp2 g h

private theorem def_truth (p : Prop) : Def1 M (fun _ => p) := by
  by_cases h : p
  · exact Def1.true.iff_of_equiv fun _ => iff_of_true trivial h
  · exact Def1.false.iff_of_equiv fun _ => iff_of_false id h

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

local macro "brdef" : tactic => `(tactic|
  repeat' first
    | assumption
    | exact id_def
    | apply all_def
    | apply Def1.and
    | apply Def1.imp
    | apply Def1.iff
    | apply Def1.or
    | apply Def1.not
    | apply comp₂ Def2.mem
    | apply comp₂ Def2.eq
    | apply comp₂ def2_subM
    | apply def_fCl
    | apply def_fPair
    | apply def_ap def_fHt
    | apply def_ap defFn2_appM
    | apply def_ap defFn2_opairM
    | apply def_proj def_fCoord
    | apply def_proj defFn1_fstM
    | apply def_proj defFn1_sndM
    | exact defFn1_fstM
    | exact defFn1_sndM
    | exact DefFn1.const _
    | exact def_truth _)

theorem def_BranchM : Def3 M BranchM := by
  apply curry₃
  unfold BranchM LowAt
  brdef

theorem def_CopyTableM (strong : Prop) {a b l r d : M → M}
    (ha : DefFn1 M a) (hb : DefFn1 M b) (hl : DefFn1 M l) (hr : DefFn1 M r) (hd : DefFn1 M d) :
    Def1 M (fun x => CopyTableM (a x) (b x) (l x) (r x) strong (d x)) := by
  unfold CopyTableM LowAt
  brdef
  all_goals first | apply def_proj ha | apply def_proj hb | apply def_proj hl | apply def_proj hr | apply def_proj hd
  all_goals brdef
#print axioms def_CopyTableM
end E949.Enc
