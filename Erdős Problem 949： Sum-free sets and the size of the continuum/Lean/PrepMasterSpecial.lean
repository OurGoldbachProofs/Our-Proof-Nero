import PrepMasterStage
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.Enc
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem matrix_fusion {A κ : M} {proj : M → M} (d : DefFn1 M proj)
    (valid : ∀ a, a ∈ₘ A → Valid κ (proj a))
    {growth : M → M → Prop} (dg : Def2 M growth)
    (possible : ∀ a, a ∈ₘ A → ∃ b, b ∈ₘ A ∧ growth a b)
    {response : M → M → M → Prop} (dr : Def3 M response)
    (seed : M) (hs : seed ∈ₘ A) :
    ∃ F : M, IsFuncM F (omegaM M) (ranM F) ∧ (F ⬝ₘ emptyM M) = seed ∧
      (∀ n : M, n ∈ₘ omegaM M → (F ⬝ₘ n) ∈ₘ A) ∧
      (∀ n : M, n ∈ₘ omegaM M → growth (F ⬝ₘ n) (F ⬝ₘ succOrdM n)) ∧
      ∀ i : M, i ∈ₘ omegaM M → ∀ u : M, u ∈ₘ atStage (proj (F ⬝ₘ i)) →
        ∃ n : M, n ∈ₘ omegaM M ∧ i ⊆ₘ n ∧
          ((∃ b : M, b ∈ₘ A ∧ growth (F ⬝ₘ n) b ∧ response (F ⬝ₘ n) u b) →
            response (F ⬝ₘ n) u (F ⬝ₘ succOrdM n)) := by
  have tasks := d.comp atStage_def
  exact fair_chain A (sUnionM (imageM A tasks)) tasks
    (fun a ha => stage_count (valid a ha))
    (fun a ha _ hu => mem_sUnionM.mpr ⟨_,(mem_imageM tasks).mpr ⟨a,ha,rfl⟩,hu⟩)
    (fun a _ => stage_nonempty (proj a)) dg possible dr seed hs

noncomputable def encodeRequest (j v e z : M) := opairM j (opairM v (opairM e z))

theorem request_iff {p j v e z : M} :
    encodeRequest j v e z ∈ₘ atStage p ↔ j ∈ₘ omegaM M ∧
      v ∈ₘ finSubM (fstM (topCode p)) ∧
      e ∈ₘ finSubM (((fstM (topCode p)) ×ₘ (fstM (topCode p))) ×ₘ (sndM (topCode p))) ∧
      z ∈ₘ finSubM (nodeCode p) := by
  simp only [encodeRequest,atStage,requests,opairM_mem_prodM]

#print axioms matrix_fusion
end E949.Prep.Code
