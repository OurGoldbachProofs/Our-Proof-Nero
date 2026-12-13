import PrepMasterSpecial
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.Enc
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

noncomputable def topSet (a : M) := fstM (topCode (fstM a))
noncomputable def height (a : M) := sndM (topCode (fstM a))
noncomputable def family (a : M) := nodeCode (fstM a)
noncomputable def vertices (a : M) := vertCode (fstM a)
noncomputable def colours (a : M) := edgeCode (fstM a)
noncomputable def traceV (u : M) := fstM (sndM u)
noncomputable def traceE (u : M) := fstM (sndM (sndM u))
noncomputable def forbid (u : M) := sndM (sndM (sndM u))

def grows (Q : ForcingPoset M) (a b : M) :=
  ple Q (sndM b) (sndM a) ∧ family a ⊆ₘ family b ∧ topSet a ⊆ₘ topSet b ∧
  ¬ topSet b ⊆ₘ topSet a ∧ height a ∈ₘ height b ∧
  ∀ y : M, y ∈ₘ family b → fstM y ⊆ₘ topSet a → y ∈ₘ family a

def responds (R : M → M → M → Prop) (_a u b : M) :=
  R (fstM u) (traceV u) b ∧ traceV u ⊆ₘ vertices b ∧ traceE u ⊆ₘ colours b ∧
    ∀ y : M, y ∈ₘ forbid u → ∀ i : M, i ∈ₘ vertices b → i ∈ₘ fstM y → i ∈ₘ traceV u

theorem grows_def (Q : ForcingPoset M) : Def2 M (grows Q) := by
  have x := defFn1_fstM (M := M)
  have y := defFn1_sndM (M := M)
  have n : DefFn1 M family := x.comp defNode
  have t : DefFn1 M topSet := (x.comp defTop).comp x
  have r : DefFn1 M height := (x.comp defTop).comp y
  apply curry₂
  unfold grows
  apply (comp₂ (def2_ple Q) (y.comp y) (x.comp y)).and
  apply (comp₂ def2_subM (x.comp n) (y.comp n)).and
  apply (comp₂ def2_subM (x.comp t) (y.comp t)).and
  apply (comp₂ def2_subM (y.comp t) (x.comp t)).not.and
  apply (comp₂ Def2.mem (x.comp r) (y.comp r)).and
  apply all_def
  exact (comp₂ Def2.mem y (x.comp (y.comp n))).imp
    ((comp₂ def2_subM (y.comp x) (x.comp (x.comp t))).imp
      (comp₂ Def2.mem y (x.comp (x.comp n))))

theorem responds_def {R : M → M → M → Prop} (d : Def3 M R) :
    Def3 M (responds R) := by
  have x := defFn1_fstM (M := M)
  have y := defFn1_sndM (M := M)
  have v : DefFn1 M vertices := x.comp defVert
  have e : DefFn1 M colours := x.comp defEdge
  have u := x.comp y
  have tv := u.comp (y.comp x)
  have te := u.comp ((y.comp y).comp x)
  have z := u.comp ((y.comp y).comp y)
  apply curry₃
  unfold responds
  apply (comp₃ d (u.comp x) tv y).and
  apply (comp₂ def2_subM tv (y.comp v)).and
  apply (comp₂ def2_subM te (y.comp e)).and
  apply all_def
  apply (comp₂ Def2.mem y (x.comp z)).imp
  apply all_def
  exact (comp₂ Def2.mem y (x.comp (x.comp (y.comp v)))).imp
    ((comp₂ Def2.mem y (x.comp (y.comp x))).imp (comp₂ Def2.mem y (x.comp (x.comp tv))))

#print axioms grows_def
#print axioms responds_def
end E949.Prep.Code
