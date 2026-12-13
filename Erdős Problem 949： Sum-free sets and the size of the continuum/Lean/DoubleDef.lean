import EncDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.Enc
open scoped FirstOrder

namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- A homogeneous row of petals. Its forbidden coordinates depend on both
the row index and the finite root, and its reference colour is read at x. -/
def Row (branch closed low : M → M) (fine mark : M → M → M) (i r x J : M) : Prop :=
  (∀ u v, u ∈ₘ J → v ∈ₘ J → u ≠ v → (branch u ∩ₘ branch v) = r) ∧
  ∀ u, u ∈ₘ J → r ⊆ₘ branch u ∧ mark r u ∈ₘ (branch u \ₘ r) ∧
    (branch u ∩ₘ (low i ∪ₘ closed r)) ⊆ₘ r ∧ fine r u = fine r x ∧ mark r u ∈ₘ domM u

variable {branch closed low : M → M} {fine mark : M → M → M}

theorem row_comp (hb : DefFn1 M branch) (hc : DefFn1 M closed) (hl : DefFn1 M low)
    (hf : DefFn2 M fine) (hm : DefFn2 M mark)
    {i r x J : M → M} (hi : DefFn1 M i) (hr : DefFn1 M r)
    (hx : DefFn1 M x) (hj : DefFn1 M J) :
    Def1 M (fun t => Row branch closed low fine mark (i t) (r t) (x t) (J t)) := by
  apply Def1.and
  · apply all_def
    apply all_def
    have first := (defFn1_fstM (M := M)).comp defFn1_fstM
    have hu := (defFn1_fstM (M := M)).comp defFn1_sndM
    have hv := defFn1_sndM (M := M)
    exact (comp₂ Def2.mem hu (first.comp hj)).imp
      ((comp₂ Def2.mem hv (first.comp hj)).imp
        ((comp₂ Def2.eq hu hv).not.imp
          (comp₂ Def2.eq ((hu.comp hb).comp2 (hv.comp hb) defFn2_interM) (first.comp hr))))
  · apply all_def
    have hu := defFn1_sndM (M := M)
    have root := (defFn1_fstM (M := M)).comp hr
    have b := hu.comp hb
    have forbidden := ((defFn1_fstM.comp hi).comp hl).comp2 (root.comp hc) defFn2_unionM
    exact (comp₂ Def2.mem hu (defFn1_fstM.comp hj)).imp
      ((comp₂ def2_subM root b).and
        ((comp₂ Def2.mem (root.comp2 hu hm) (b.comp2 root defFn2_sdiffM)).and
          ((comp₂ def2_subM (b.comp2 forbidden defFn2_interM) root).and
            ((comp₂ Def2.eq (root.comp2 hu hf) (root.comp2 (defFn1_fstM.comp hx) hf)).and
              (comp₂ Def2.mem (root.comp2 hu hm) (hu.comp defFn1_domM))))))

theorem row_def (hb : DefFn1 M branch) (hc : DefFn1 M closed) (hl : DefFn1 M low)
    (hf : DefFn2 M fine) (hm : DefFn2 M mark) :
    Definable M (fun a : Fin 4 → M =>
      Row branch closed low fine mark (a 0) (a 1) (a 2) (a 3)) := by
  have triple : Def3 M (fun ir x J => Row branch closed low fine mark
      (fstM ir) (sndM ir) x J) :=
    curry₃ (P := fun ir x J => Row branch closed low fine mark (fstM ir) (sndM ir) x J)
      (row_comp hb hc hl hf hm
        ((defFn1_fstM.comp defFn1_fstM).comp defFn1_fstM)
        ((defFn1_fstM.comp defFn1_fstM).comp defFn1_sndM)
        (defFn1_fstM.comp defFn1_sndM) defFn1_sndM)
  have h5 : Definable M (fun a : Fin 5 → M => opairM (a 0) (a 1) = a 4 ∧
      Row branch closed low fine mark (fstM (a 4)) (sndM (a 4)) (a 2) (a 3)) :=
    (Definable.reindex (g := (![0,1,4] : Fin 3 → Fin 5)) defFn2_opairM).and
      (Definable.reindex (g := (![4,2,3] : Fin 3 → Fin 5)) triple)
  exact (Definable.ex h5).iff_of_equiv fun a => by
    simp [Fin.snoc,fstM_opairM,sndM_opairM]
    rfl

#print axioms row_def
end E949.Double
