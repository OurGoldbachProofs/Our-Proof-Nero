import PrepLayerDecide
open FirstOrder FirstOrder.Language Erdos1127
open scoped FirstOrder
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
namespace E949.Layer
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

def reads (H z : M) := ∃ p, p ∈ₘ H ∧
  opairM (sndM (fstM z)) (sndM z) ∈ₘ ((sndM p) ⬝ₘ fstM (fstM z))

theorem reads_def (H : M) : Def1 M (reads H) := by
  have key := DefFn1.comp2 (DefFn1.comp (defFn1_fstM (M := M)) defFn1_sndM) defFn1_sndM defFn2_opairM
  have idx := DefFn1.comp (defFn1_fstM (M := M)) defFn1_fstM
  have aux : Definable M (fun a : Fin 4 → M =>
      sndM (a 1) = a 2 ∧ fstM (fstM (a 0)) = a 3 ∧
      opairM (sndM (fstM (a 0))) (sndM (a 0)) ∈ₘ (a 2 ⬝ₘ a 3)) := by
    have d : Def3 M (fun z p i => opairM (sndM (fstM z)) (sndM z) ∈ₘ (p ⬝ₘ i)) := by
      have h5 : Definable M (fun a : Fin 5 → M =>
          opairM (sndM (fstM (a 0))) (sndM (a 0)) = a 3 ∧ (a 1 ⬝ₘ a 2) = a 4 ∧ a 3 ∈ₘ a 4) :=
        (Definable.iff_of_equiv (fun _ => by simp) (Definable.reindex (g := (![0,3] : Fin 2 → Fin 5)) key)).and
        ((Definable.iff_of_equiv (fun _ => by simp) (Definable.reindex (g := (![1,2,4] : Fin 3 → Fin 5)) defFn2_appM)).and
        (Definable.iff_of_equiv (fun _ => by simp) (Definable.reindex (g := (![3,4] : Fin 2 → Fin 5)) Def2.mem)))
      have h := (Definable.ex h5).iff_of_equiv fun _ => by simp [Fin.snoc]; rfl
      exact (Definable.ex h).iff_of_equiv fun _ => by simp [Fin.snoc]; rfl
    exact (Definable.iff_of_equiv (fun _ => by simp) (Definable.reindex (g := (![1,2] : Fin 2 → Fin 4)) defFn1_sndM)).and
      ((Definable.iff_of_equiv (fun _ => by simp) (Definable.reindex (g := (![0,3] : Fin 2 → Fin 4)) idx)).and
      (Definable.iff_of_equiv (fun _ => by simp) (Definable.reindex (g := (![0,2,3] : Fin 3 → Fin 4)) d)))
  have h := (Definable.ex aux).iff_of_equiv fun _ => by simp [Fin.snoc]; rfl
  exact Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const H)).and
    ((Definable.ex h).iff_of_equiv fun _ => by simp [Fin.snoc]))

#print axioms reads_def
end E949.Layer

