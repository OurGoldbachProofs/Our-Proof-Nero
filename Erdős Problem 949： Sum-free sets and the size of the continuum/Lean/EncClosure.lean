import Finite949

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder

namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

def Closed (U : M) (rule : M → M → Prop) (A : M) :=
  ∀ F : M, F ∈ₘ finSubM A → ∀ x : M, x ∈ₘ U → rule F x → x ∈ₘ A

def Least (U : M) (rule : M → M → Prop) (x : M) :=
  x ∈ₘ U ∧ ∀ A : M, A ⊆ₘ U → Closed U rule A → x ∈ₘ A

theorem least_step {U F x : M} {rule : M → M → Prop}
    (hf : IsFiniteM F) (hy : ∀ y : M, y ∈ₘ F → Least U rule y)
    (hx : x ∈ₘ U) (h : rule F x) : Least U rule x :=
  ⟨hx, fun A sub cl => cl F (mem_finSubM.mpr ⟨fun y h => (hy y h).2 A sub cl, hf⟩) x hx h⟩

theorem fin_subset_def : Def2 M (fun F A => F ∈ₘ finSubM A) :=
  (def2_subM.and (Def2.of_def1_left def1_isFiniteM)).iff_of_equiv
    fun _ _ => mem_finSubM.symm

theorem rule_closed_def (U : M) {rule : M → M → Prop} (hr : Def2 M rule) :
    Def1 M (Closed U rule) :=
  Def1.all_of_def2 (fin_subset_def.swap.imp (Def2.all_of_def3
    ((Def3.of_def1_2 (Def1.mem_const U)).imp
      ((Def3.of_def2_12 hr).imp (Def3.of_def2_02 Def2.mem.swap)))))

theorem least_def (U : M) {rule : M → M → Prop} (hr : Def2 M rule) :
    Def1 M (Least U rule) :=
  (Def1.mem_const U).and (Def1.all_of_def2
    ((Def2.of_def1_right (Def1.of_def2_right U def2_subM)).imp
      ((Def2.of_def1_right (rule_closed_def U hr)).imp Def2.mem)))

#print axioms least_def
#print axioms least_step
end E949.Enc
