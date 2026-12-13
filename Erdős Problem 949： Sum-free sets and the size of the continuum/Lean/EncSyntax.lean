import EncClosureInd
import EncHullAbs
import EncAffineImage

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
open E949.Iso E949.Syntax949
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
noncomputable section

/-- A family of internal finite-dimensional spaces covering all natural dimensions. -/
structure Atlas (D : M) (add : M → M → M) : Prop where
  localSpace : ∀ U, U ∈ₘ D → ∃ n : ℕ, ∃ A : Presentation M (Space n), A.U = U ∧ A.add = add
  dimension : ∀ n : ℕ, ∃ A : Presentation M (Space n), A.U ∈ₘ D ∧ A.add = add

def syntaxUniverse (D : M) := D ×ₘ powersetM (sUnionM D)

variable (add : M → M → M) (had : DefFn2 M add)
def syntaxStep (L p : M) :=
  let U := fstM p
  let S := sndM p
  S ⊆ₘ U ∧ (
    IsFiniteM S ∨ S = U ∨
    (∃ a b, a ∈ₘ L ∧ b ∈ₘ L ∧ fstM a = U ∧ fstM b = U ∧
      (S = (sndM a ∪ₘ sndM b) ∨ S = (sndM a ∩ₘ sndM b))) ∨
    (∃ a, a ∈ₘ L ∧ fstM a = U ∧ S = dyHullM U add had (sndM a)) ∨
    (∃ a f, a ∈ₘ L ∧ MidMapM (fstM a) U add add f ∧ S = affineImageM f (sndM a)) ∨
    (∃ a f, a ∈ₘ L ∧ MidMapM U (fstM a) add add f ∧
      S = affinePreimageM (opairM U f) (sndM a)))

def GeneratedM (D U S : M) := Least (syntaxUniverse D) (syntaxStep add had) (opairM U S)

theorem syntaxStep_def : Def2 M (syntaxStep add had) := by
  unfold syntaxStep
  dsimp only
  apply curry₂
  have u : DefFn1 M (fun t => fstM (sndM t)) := defFn1_sndM.comp defFn1_fstM
  have s : DefFn1 M (fun t => sndM (sndM t)) := defFn1_sndM.comp defFn1_sndM
  refine (comp₂ def2_subM s u).and ((Def1.comp_fn s def1_isFiniteM).or
    ((s.eq_fn u).or (Def1.or ?_ (Def1.or ?_ (Def1.or ?_ ?_)))))
  · apply ex_def
    apply ex_def
    have pr := defFn1_fstM (M := M) |>.comp defFn1_fstM
    have a := defFn1_fstM (M := M) |>.comp defFn1_sndM
    have b := defFn1_sndM (M := M)
    have sa := a.comp defFn1_sndM
    have sb := b.comp defFn1_sndM
    exact (comp₂ Def2.mem a (pr.comp defFn1_fstM)).and
      ((comp₂ Def2.mem b (pr.comp defFn1_fstM)).and
      (((a.comp defFn1_fstM).eq_fn (pr.comp u)).and
      (((b.comp defFn1_fstM).eq_fn (pr.comp u)).and
      (((pr.comp s).eq_fn (sa.comp2 sb defFn2_unionM)).or
       ((pr.comp s).eq_fn (sa.comp2 sb defFn2_interM))))))
  · apply ex_def
    have pr := defFn1_fstM (M := M)
    have a := defFn1_sndM (M := M)
    exact (comp₂ Def2.mem a (pr.comp defFn1_fstM)).and
      (((a.comp defFn1_fstM).eq_fn (pr.comp u)).and
      ((pr.comp s).eq_fn ((pr.comp u).comp2 (a.comp defFn1_sndM) (defFn2_dyHullM add had))))
  · apply ex_def
    apply ex_def
    have pr := defFn1_fstM (M := M) |>.comp defFn1_fstM
    have a := defFn1_fstM (M := M) |>.comp defFn1_sndM
    have f := defFn1_sndM (M := M)
    exact (comp₂ Def2.mem a (pr.comp defFn1_fstM)).and
      ((comp₃ (def_MidMapM had had) (a.comp defFn1_fstM) (pr.comp u) f).and
      ((pr.comp s).eq_fn (f.comp2 (a.comp defFn1_sndM) def_affineImageM)))
  · apply ex_def
    apply ex_def
    have pr := defFn1_fstM (M := M) |>.comp defFn1_fstM
    have a := defFn1_fstM (M := M) |>.comp defFn1_sndM
    have f := defFn1_sndM (M := M)
    exact (comp₂ Def2.mem a (pr.comp defFn1_fstM)).and
      ((comp₃ (def_MidMapM had had) (pr.comp u) (a.comp defFn1_fstM) f).and
      ((pr.comp s).eq_fn (((pr.comp u).comp2 f defFn2_opairM).comp2
        (a.comp defFn1_sndM) def_affinePreimageM)))

theorem generatedM_def (D : M) : Def2 M (GeneratedM add had D) := by
  apply curry₂
  exact Def1.comp_fn (defFn1_fstM.comp2 defFn1_sndM defFn2_opairM)
    (least_def _ (syntaxStep_def add had))

#print axioms generatedM_def
end
end E949.Enc
