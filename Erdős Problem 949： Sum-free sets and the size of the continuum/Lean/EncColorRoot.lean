import EncColorDef
import LargeDeltaGroup
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Cohen Erdos1127.Constructible
open scoped FirstOrder
namespace E949.Enc.Colors
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
noncomputable section

variable {enum : M → M} (he : DefFn1 M enum) {R T : M → M → M → Prop} (hr : Def3 M R) (ht : Def3 M T)

theorem root_def : DefFn2 M (mark length_fn he) := by
  apply fn₂
  apply Def2.iff_of_equiv (R := fun p v => ∀ t : M,
    t ∈ₘ v ↔ t ∈ₘ (fstM p ×ₘ omegaM M) ∧ marking length enum (sndM p) t)
  · intro p v
    exact ⟨fun h => extM fun t => (mem_sepM _).trans (h t).symm,by rintro rfl t; exact mem_sepM _⟩
  apply Def2.all_of_def3
  refine (Def3.of_def2_12 Def2.mem.swap).iff ?_
  apply curry₃
  have a := defFn1_fstM.comp (defFn1_fstM (M := M))
  exact (comp₂ Def2.mem defFn1_sndM ((a.comp defFn1_fstM).comp2
    (DefFn1.const _) defFn2_prodM)).and (comp₂ (mark_def length_fn he)
      (a.comp defFn1_sndM) defFn1_sndM)

theorem paint_def2 (Q : M) : DefFn2 M (paint he hr ht Q) := by
  apply fn₂
  have f := defFn1_sndM (M := M)
  exact (f.comp length_fn).comp2
    ((f.comp (spec_def length_fn he defFn1_sndM Q)).comp2
      ((defFn1_fstM.comp2 f (root_def he)).comp2
        ((f.comp (tag_def length_fn he hr)).comp2
          (f.comp (tag_def length_fn he ht)) defFn2_opairM) defFn2_opairM)
      defFn2_opairM) defFn2_opairM

theorem mark_subset {r s p q : M} (sub : s ⊆ₘ r) (h : mark length_fn he r p = mark length_fn he r q) :
    mark length_fn he s p = mark length_fn he s q := by
  have aux : ∀ t u, u ∈ₘ mark length_fn he s t ↔
      u ∈ₘ s ×ₘ omegaM M ∧ u ∈ₘ mark length_fn he r t := by
    intro t u
    rw [mark,mark,mem_sepM,mem_sepM]
    constructor
    · rintro ⟨hm,hp⟩
      refine ⟨hm,?_,hp⟩
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prodM.mp hm
      exact opairM_mem_prodM.mpr ⟨sub _ hx,hy⟩
    · exact fun h => ⟨h.1,h.2.2⟩
  exact extM fun u => by rw [aux,aux,h]

theorem paint_subset {r s p q Q : M} (sub : s ⊆ₘ r)
    (h : paint he hr ht Q r p = paint he hr ht Q r q) :
    paint he hr ht Q s p = paint he hr ht Q s q := by
  obtain ⟨a,h⟩ := opairM_inj h
  obtain ⟨b,h⟩ := opairM_inj h
  obtain ⟨c,d⟩ := opairM_inj h
  exact congrArg₂ opairM a (congrArg₂ opairM b (congrArg₂ opairM (mark_subset he sub c) d))

#print axioms paint_def2
#print axioms paint_subset
end
end E949.Enc.Colors
