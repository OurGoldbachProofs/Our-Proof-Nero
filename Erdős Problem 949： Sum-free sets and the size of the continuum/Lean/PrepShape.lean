import PrepMorassRep
import EncDef
import CHRequests
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.Enc
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
noncomputable section
def normImg {f : M → M → M} (df : DefFn2 M f) (e X : M) :=
  imageM X (df.fix_left e)
theorem defImg {f : M → M → M} (df : DefFn2 M f) :
    DefFn2 M (normImg df) := by
  apply fn₂
  apply CHStage.defined_set
  apply curry₂
  apply Def1.iff_of_equiv (P := fun t => ∃ a : M,
    a ∈ₘ sndM (fstM t) ∧ f (fstM (fstM t)) a = sndM t)
  · intro t
    exact (mem_imageM (df.fix_left _)).symm
  apply ex_def
  have x := defFn1_fstM (M := M)
  have y := defFn1_sndM (M := M)
  exact (comp₂ Def2.mem y (x.comp (x.comp y))).and
    (comp₃ df (x.comp (x.comp x)) y (x.comp y))

def normNode (e n : M) :=
  opairM (normImg defFn2_appM e (fstM n)) (sndM n)
def normEdge (e n : M) :=
  opairM (opairM (e ⬝ₘ fstM (fstM n)) (e ⬝ₘ sndM (fstM n))) (sndM n)
theorem defNormNode : DefFn2 M normNode := by
  apply fn₂
  have x := defFn1_fstM (M := M)
  have y := defFn1_sndM (M := M)
  exact (x.comp2 (y.comp x) (defImg defFn2_appM)).comp2 (y.comp y) defFn2_opairM
theorem defNormEdge : DefFn2 M normEdge := by
  apply fn₂
  have x := defFn1_fstM (M := M)
  have y := defFn1_sndM (M := M)
  have a := x.comp2 (y.comp (x.comp x)) defFn2_appM
  have b := x.comp2 (y.comp (x.comp y)) defFn2_appM
  exact (a.comp2 b defFn2_opairM).comp2 (y.comp y) defFn2_opairM

def shape (p e : M) : M :=
  opairM (opairM (opairM
    (opairM (normImg defNormNode e (nodeCode p)) (normImg defNormNode e (sideCode p)))
    (opairM (normImg defFn2_appM e (fstM (topCode p))) (normImg defFn2_appM e (vertCode p))))
    (normImg defNormEdge e (edgeCode p))) (sndM (topCode p))
theorem defShape : DefFn2 M shape := by
  apply fn₂
  have x := defFn1_fstM (M := M)
  have y := defFn1_sndM (M := M)
  have n := y.comp2 (x.comp defNode) (defImg defNormNode)
  have s := y.comp2 (x.comp defSide) (defImg defNormNode)
  have t := y.comp2 (x.comp (defTop.comp x)) (defImg defFn2_appM)
  have v := y.comp2 (x.comp defVert) (defImg defFn2_appM)
  have e := y.comp2 (x.comp defEdge) (defImg defNormEdge)
  exact (((n.comp2 s defFn2_opairM).comp2 (t.comp2 v defFn2_opairM)
    defFn2_opairM).comp2 e defFn2_opairM).comp2 (x.comp (defTop.comp y)) defFn2_opairM
#print axioms defShape
end
end E949.Prep.Code
