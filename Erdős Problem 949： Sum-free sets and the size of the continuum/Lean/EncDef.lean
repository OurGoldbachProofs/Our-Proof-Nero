import Finite949

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem comp₂ {R : M → M → Prop} {f g : M → M}
    (hr : Def2 M R) (hf : DefFn1 M f) (hg : DefFn1 M g) :
    Def1 M (fun x => R (f x) (g x)) := by
  have h := Def1.ex_of_def2 (hf.and (Def2.ex_of_def3
    ((Def3.of_def2_02 hg).and (Def3.of_def2_12 hr))))
  exact h.iff_of_equiv fun x => by simp

theorem id_def : DefFn1 M (fun x => x) := Def2.eq

theorem curry₂ {P : M → M → Prop}
    (hp : Def1 M (fun x => P (fstM x) (sndM x))) : Def2 M P := by
  have h := Def2.ex_of_def3 (defFn2_opairM.and (Def3.of_def1_2 hp))
  exact h.iff_of_equiv fun x y => by simp [fstM_opairM,sndM_opairM]

theorem curry₃ {P : M → M → M → Prop}
    (hp : Def1 M (fun x => P (fstM (fstM x)) (sndM (fstM x)) (sndM x))) : Def3 M P := by
  have p : Def2 M (fun x y => P (fstM x) (sndM x) y) := curry₂ hp
  have h4 : Definable M (fun a : Fin 4 → M =>
      opairM (a 0) (a 1) = a 3 ∧ P (fstM (a 3)) (sndM (a 3)) (a 2)) :=
    (Definable.reindex (g := (![0,1,3] : Fin 3 → Fin 4)) defFn2_opairM).and
      (Definable.reindex (g := (![3,2] : Fin 2 → Fin 4)) p)
  exact (Definable.ex h4).iff_of_equiv fun a => by
    simp [Fin.snoc,fstM_opairM,sndM_opairM]
    <;> rfl

theorem all_def {P : M → M → Prop} (h : Def1 M (fun t => P (fstM t) (sndM t))) :
    Def1 M (fun x => ∀ y, P x y) :=
  Def1.all_of_def2 (curry₂ h)

theorem ex_def {P : M → M → Prop} (h : Def1 M (fun t => P (fstM t) (sndM t))) :
    Def1 M (fun x => ∃ y, P x y) :=
  Def1.ex_of_def2 (curry₂ h)

theorem comp₃ {R : M → M → M → Prop} {f g h : M → M}
    (hr : Def3 M R) (hf : DefFn1 M f) (hg : DefFn1 M g) (hh : DefFn1 M h) :
    Def1 M (fun x => R (f x) (g x) (h x)) := by
  have h4 : Definable M (fun a : Fin 4 → M =>
      h (a 0) = a 3 ∧ R (a 1) (a 2) (a 3)) :=
    (Definable.reindex (g := (![0,3] : Fin 2 → Fin 4)) hh).and
      (Definable.reindex (g := (![1,2,3] : Fin 3 → Fin 4)) hr)
  have h3 : Def3 M (fun x y z => R y z (h x)) := by
    exact (Definable.ex h4).iff_of_equiv fun a => by simp [Fin.snoc]; rfl
  have d := Def1.ex_of_def2 (hf.and (Def2.ex_of_def3 ((Def3.of_def2_02 hg).and h3)))
  exact d.iff_of_equiv fun x => by simp

theorem fn₂ {f : M → M → M}
    (h : DefFn1 M (fun t => f (fstM t) (sndM t))) : DefFn2 M f :=
  curry₃ (P := fun x y z => f x y = z)
    ((defFn1_fstM.comp h).eq_fn defFn1_sndM)

theorem mkFn {f : M → M}
    (h : Def1 M (fun t => f (fstM t) = sndM t)) : DefFn1 M f :=
  curry₂ (P := fun a b => f a = b) h

end E949.Enc
