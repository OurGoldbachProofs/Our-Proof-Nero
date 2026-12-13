import CHStage
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder

namespace E949.CHStage
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem funs_mono {X Y D : M} (h : CardLeM X Y) :
    CardLeM (funsM D X) (funsM D Y) := by
  obtain ⟨e,he,hinj⟩ := h
  have hh : DefFn2 M (fun f x => e ⬝ₘ (f ⬝ₘ x)) := by
    have h4 : Definable M (fun a : Fin 4 → M =>
        (a 0 ⬝ₘ a 1) = a 3 ∧ (e ⬝ₘ a 3) = a 2) :=
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![0,1,3] : Fin 3 → Fin 4)) defFn2_appM)).and
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![3,2] : Fin 2 → Fin 4)) (DefFn2.fix_left defFn2_appM e)))
    apply Def3.iff_of_equiv (R := fun f x z => ∃ y, (f ⬝ₘ x) = y ∧ (e ⬝ₘ y) = z)
    · intro f x z; simp
    · exact (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have rel : Def3 M (fun f g x => (e ⬝ₘ (f ⬝ₘ x)) = (g ⬝ₘ x)) := by
    have h4 : Definable M (fun a : Fin 4 → M =>
        (e ⬝ₘ (a 0 ⬝ₘ a 2)) = a 3 ∧ (a 1 ⬝ₘ a 2) = a 3) :=
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![0,2,3] : Fin 3 → Fin 4)) hh)).and
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![1,2,3] : Fin 3 → Fin 4)) defFn2_appM))
    apply Def3.iff_of_equiv (R := fun f g x => ∃ z, (e ⬝ₘ (f ⬝ₘ x)) = z ∧ (g ⬝ₘ x) = z)
    · intro f g x; simp [eq_comm]
    · exact (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have defn := Def2.all_of_def3 ((Def3.of_def1_2 (Def1.mem_const D)).imp rel)
  have total : ∀ f, f ∈ₘ funsM D X → ∃ g, g ∈ₘ funsM D Y ∧
      ∀ x, x ∈ₘ D → (e ⬝ₘ (f ⬝ₘ x)) = (g ⬝ₘ x) := by
    intro f hf
    exact ⟨compM e f D,mem_funsM.mpr (isFuncM_compM (mem_funsM.mp hf) he),
      fun _ hx => (appM_compM (mem_funsM.mp hf) he hx).symm⟩
  obtain ⟨G,hG,spec⟩ := CH.select_internal _ _ defn total
  have inside := fun f hf => (spec f hf).1
  refine ⟨mkFuncM _ hG,isFuncM_mkFuncM hG inside,?_⟩
  intro f hf g hg eq
  rw [appM_mkFuncM hG inside hf,appM_mkFuncM hG inside hg] at eq
  apply func_extM (mem_funsM.mp hf) (mem_funsM.mp hg)
  intro x hx
  apply hinj _ (appM_mem (mem_funsM.mp hf) hx) _ (appM_mem (mem_funsM.mp hg) hx)
  rw [(spec f hf).2 x hx,(spec g hg).2 x hx,eq]

#print axioms funs_mono
end E949.CHStage
