import CHSelect
import Erdos1127.Model.Bridge

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- Simultaneous internal selection of a group, its finite root and a
representative. The index set may be any internal set. -/
theorem choose_groups {I E κ : M} {size : M → M} (hs : DefFn1 M size)
    {P : M → M → M → M → Prop}
    (hp : Definable M (fun a : Fin 4 → M => P (a 0) (a 1) (a 2) (a 3)))
    (exists_group : ∀ i, i ∈ₘ I → ∃ J r x : M, J ⊆ₘ E ∧ CardEqM J (size i) ∧
      r ∈ₘ finSubM κ ∧ x ∈ₘ J ∧ P i r x J) :
    ∃ group root rep : M → M, DefFn1 M group ∧ DefFn1 M root ∧ DefFn1 M rep ∧
      ∀ i, i ∈ₘ I → group i ⊆ₘ E ∧ CardEqM (group i) (size i) ∧
        root i ∈ₘ finSubM κ ∧ rep i ∈ₘ group i ∧ P i (root i) (rep i) (group i) := by
  let W := finSubM κ ×ₘ (E ×ₘ powersetM E)
  let Q := fun i w : M => ∃ r x J : M, fstM w = r ∧ fstM (sndM w) = x ∧
    sndM (sndM w) = J ∧ J ⊆ₘ E ∧ CardEqM J (size i) ∧ r ∈ₘ finSubM κ ∧ x ∈ₘ J ∧ P i r x J
  have hcard : Def2 M (fun i J => CardEqM J (size i)) := by
    apply (Def2.ex_of_def3 ((Def3.of_def2_02 hs).and (Def3.of_def2_12 def2_cardEqM))).iff_of_equiv
    intro i J
    simp
  have h5 : Definable M (fun a : Fin 5 → M =>
      fstM (a 1) = a 2 ∧ fstM (sndM (a 1)) = a 3 ∧ sndM (sndM (a 1)) = a 4 ∧
      a 4 ⊆ₘ E ∧ CardEqM (a 4) (size (a 0)) ∧ a 2 ∈ₘ finSubM κ ∧
      a 3 ∈ₘ a 4 ∧ P (a 0) (a 2) (a 3) (a 4)) :=
    (Definable.reindex (g := (![1,2] : Fin 2 → Fin 5)) defFn1_fstM).and
    ((Definable.reindex (g := (![1,3] : Fin 2 → Fin 5)) (defFn1_sndM.comp defFn1_fstM)).and
    ((Definable.reindex (g := (![1,4] : Fin 2 → Fin 5)) (defFn1_sndM.comp defFn1_sndM)).and
    ((Definable.reindex (g := (![4] : Fin 1 → Fin 5)) (Def1.of_def2_right E def2_subM)).and
    ((Definable.reindex (g := (![0,4] : Fin 2 → Fin 5)) hcard).and
    ((Definable.reindex (g := (![2] : Fin 1 → Fin 5)) (Def1.mem_const (finSubM κ))).and
    ((Definable.mem 3 4).and (Definable.reindex (g := (![0,2,3,4] : Fin 4 → Fin 5)) hp)))))))
  have hq : Def2 M Q := by
    exact (Definable.ex (Definable.ex (Definable.ex h5))).iff_of_equiv fun a => by
      simp only [Fin.snoc]; rfl
  obtain ⟨f,hf,spec⟩ := CH.select_internal I W hq (by
    intro i hi
    obtain ⟨J,r,x,hj,hc,hr,hx,hp'⟩ := exists_group i hi
    refine ⟨opairM r (opairM x J),opairM_mem_prodM.mpr
      ⟨hr,opairM_mem_prodM.mpr ⟨hj _ hx,mem_powersetM.mpr hj⟩⟩,r,x,J,
      fstM_opairM _ _,?_,?_,hj,hc,hr,hx,hp'⟩
    · rw [sndM_opairM,fstM_opairM]
    · rw [sndM_opairM,sndM_opairM])
  refine ⟨fun i => sndM (sndM (f i)),fun i => fstM (f i),fun i => fstM (sndM (f i)),
    (hf.comp defFn1_sndM).comp defFn1_sndM,hf.comp defFn1_fstM,
    (hf.comp defFn1_sndM).comp defFn1_fstM,?_⟩
  intro i hi
  obtain ⟨r,x,J,rfl,rfl,rfl,result⟩ := (spec i hi).2
  exact result

#print axioms choose_groups
end E949.Double
