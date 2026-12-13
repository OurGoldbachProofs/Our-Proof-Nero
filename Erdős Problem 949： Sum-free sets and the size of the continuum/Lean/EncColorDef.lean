import EncColorPull
import LargeDeltaGroup
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Cohen Erdos1127.Constructible
open scoped FirstOrder
namespace E949.Enc.Colors
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
noncomputable section

variable {size enum spec : M → M} (hs : DefFn1 M size) (he : DefFn1 M enum)
    (hd : DefFn1 M spec)

include hs he hd in
theorem vec_def (Q : M) :
    DefFn1 M (fun p => pullVec (size p) (enum p) Q (spec p)) := by
  apply Def2.iff_of_equiv (R := fun p v => ∀ t : M,
    t ∈ₘ v ↔ t ∈ₘ (size p ×ₘ Q) ∧ matchAt (enum p) (spec p) t)
  · intro p v
    exact ⟨fun h => extM fun t => (pullVec_iff _ _ _ _ _).trans (h t).symm,
      by rintro rfl t; exact pullVec_iff _ _ _ _ _⟩
  apply Def2.all_of_def3
  refine (Def3.of_def2_12 Def2.mem.swap).iff ?_
  apply curry₃
  have a := defFn1_fstM.comp (defFn1_fstM (M := M))
  exact (comp₂ Def2.mem defFn1_sndM ((a.comp hs).comp2 (DefFn1.const _) defFn2_prodM)).and
    (comp₃ match_def (a.comp he) (a.comp hd) defFn1_sndM)

include hs he hd in
theorem spec_def (Q : M) :
    DefFn1 M (fun p => pullSpec (size p) (enum p) Q (spec p)) := by
  apply Def2.iff_of_equiv (R := fun p v => ∀ t : M,
    t ∈ₘ v ↔ ∃ x : M, x ∈ₘ spec p ∧ pullVec (size p) (enum p) Q x = t)
  · intro p v
    exact ⟨fun h => extM fun t => pullSpec_iff.trans (h t).symm,
      by rintro rfl t; exact pullSpec_iff⟩
  apply Def2.all_of_def3
  refine (Def3.of_def2_12 Def2.mem.swap).iff ?_
  apply curry₃
  apply ex_def
  have a := (defFn1_fstM.comp defFn1_fstM).comp (defFn1_fstM (M := M))
  exact (comp₂ Def2.mem defFn1_sndM (a.comp hd)).and
    ((vec_def (a.comp hs) (a.comp he) defFn1_sndM Q).eq_fn
      (defFn1_fstM.comp defFn1_sndM))

def length (p : M) := cardM (fstM p)
theorem length_fn : DefFn1 M (length (M := M)) := defFn1_fstM.comp defFn1_cardM

variable {R T : M → M → M → Prop} (hr : Def3 M R) (ht : Def3 M T)
def paint (Q r : M) :=
  code length_fn he hr ht (fun p => pullSpec (length p) (enum p) Q (sndM p)) r

theorem paint_def (Q r : M) : DefFn1 M (paint he hr ht Q r) :=
  code_fn _ _ _ _ (spec_def length_fn he defFn1_sndM Q) _

theorem paint_mem {r p Q L : M} (fr : IsFiniteM r) (fp : IsFiniteM (fstM p))
    (hl : pullSpec (length p) (enum p) Q (sndM p) ∈ₘ L) :
    paint he hr ht Q r p ∈ₘ palette r L :=
  code_mem _ _ _ _ (isFiniteM_iff_cardM_mem_omegaM.mp fp) fr hl

theorem paint_eq {r p q Q : M} (fp : IsFiniteM (fstM p))
    (h : paint he hr ht Q r p = paint he hr ht Q r q) :
    length p = length q ∧
    pullSpec (length p) (enum p) Q (sndM p) = pullSpec (length q) (enum q) Q (sndM q) ∧
    (∀ i, i ∈ₘ length p → (enum p ⬝ₘ i) ∈ₘ r → (enum q ⬝ₘ i) = (enum p ⬝ₘ i)) ∧
    agrees length enum p q R ∧ agrees length enum p q T :=
  code_eq length_fn he hr ht (p := p) (q := q) (r := r)
    (spec := fun a => pullSpec (length a) (enum a) Q (sndM a)) (isFiniteM_iff_cardM_mem_omegaM.mp fp) h
#print axioms paint_def
#print axioms paint_eq
end
end E949.Enc.Colors
