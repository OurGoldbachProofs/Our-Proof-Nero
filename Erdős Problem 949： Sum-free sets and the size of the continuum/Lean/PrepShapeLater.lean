import PrepMasterLimitSpec
import PrepShapeMem
import Finite949
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.Enc
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

def Later (R : M → Prop) := ∃ i : M, i ∈ₘ omegaM M ∧
  ∀ n : M, n ∈ₘ omegaM M → i ⊆ₘ n → R n

theorem Later.map {R S : M → Prop} (h : Later R) (f : ∀ i, R i → S i) : Later S := by
  obtain ⟨i,hi,w⟩ := h
  exact ⟨i,hi,fun n hn sub => f n (w n hn sub)⟩

theorem Later.both {R S : M → Prop} (h : Later R) (k : Later S) :
    Later (fun i => R i ∧ S i) := by
  obtain ⟨i,hi,w⟩ := h
  obtain ⟨j,hj,v⟩ := k
  have oi := isOrdinalM_mem omegaM_isOrdinal hi
  have oj := isOrdinalM_mem omegaM_isOrdinal hj
  rcases ord_trichotomy oi oj with lt|rfl|lt
  · exact ⟨j,hj,fun n hn sub => ⟨w n hn (fun x hx => sub x (oj.1 _ lt _ hx)),v n hn sub⟩⟩
  · exact ⟨i,hi,fun n hn sub => ⟨w n hn sub,v n hn sub⟩⟩
  · exact ⟨i,hi,fun n hn sub => ⟨w n hn sub,v n hn (fun x hx => sub x (oi.1 _ lt _ hx))⟩⟩

theorem Later.finite {A : Set M} (fin : A.Finite) {R : M → M → Prop}
    (h : ∀ x ∈ A, Later (R x)) : Later (fun i => ∀ x ∈ A, R x i) := by
  induction A,fin using Set.Finite.induction_on with
  | empty => exact ⟨_,mem_omegaM_zero,fun _ _ _ _ hx => by simp at hx⟩
  | @insert x S _ _ ih =>
    apply ((h x (Set.mem_insert _ _)).both
      (ih fun a ha => h a (Set.mem_insert_of_mem _ ha))).map
    rintro i ⟨hx,hs⟩ a (rfl|ha)
    · exact hx
    · exact hs a ha

noncomputable def insideV (b q : M) := vertCode q ∩ₘ fstM (topCode b)
noncomputable def insideE (b q : M) := edgeCode q ∩ₘ
  (((insideV b q) ×ₘ (insideV b q)) ×ₘ sndM (topCode b))
#print axioms Later.finite
end E949.Prep.Code
