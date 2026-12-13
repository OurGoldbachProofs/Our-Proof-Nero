import PrepMasterResponse
import PrepColourBase

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.Enc
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

noncomputable def limitSet (F : M) (proj : M → M) (d : DefFn1 M proj) : M :=
  sUnionM (imageM (ranM F) d)

variable {F : M} (hf : IsFuncM F (omegaM M) (ranM F)) {proj : M → M} (d : DefFn1 M proj)
include hf

theorem mem_limitSet {x : M} :
    x ∈ₘ limitSet F proj d ↔ ∃ n, n ∈ₘ omegaM M ∧ x ∈ₘ proj (F ⬝ₘ n) := by
  constructor
  · intro hx
    obtain ⟨A,hA,hx⟩ := mem_sUnionM.mp hx
    obtain ⟨v,hv,rfl⟩ := (mem_imageM d).mp hA
    obtain ⟨n,hn,rfl⟩ := (CHStage.range_iff hf).mp hv
    exact ⟨n,hn,hx⟩
  · rintro ⟨n,hn,hx⟩
    have hv := (CHStage.range_iff hf (Y := F ⬝ₘ n)).mpr ⟨n,hn,rfl⟩
    exact mem_sUnionM.mpr ⟨_,(mem_imageM d).mpr ⟨_,hv,rfl⟩,hx⟩

theorem count_limitSet
    (h : ∀ n, n ∈ₘ omegaM M → CardLeM (proj (F ⬝ₘ n)) (omegaM M)) :
    CardLeM (limitSet F proj d) (omegaM M) := by
  apply cardLeM_sUnion Colour.inf (CHStage.image_bound d (CHStage.range_bound hf (cardLeM_refl _)))
  intro A hA
  obtain ⟨v,hv,rfl⟩ := (mem_imageM d).mp hA
  obtain ⟨n,hn,rfl⟩ := (CHStage.range_iff hf).mp hv
  exact h n hn

theorem level_limitSet
    (h : ∀ n, n ∈ₘ omegaM M → proj (F ⬝ₘ n) ∈ₘ succCardM (omegaM M)) :
    limitSet F proj d ∈ₘ succCardM (omegaM M) := by
  refine Colour.union_ord ?_ (CHStage.image_bound d (CHStage.range_bound hf (cardLeM_refl _)))
  intro A hA
  obtain ⟨v,hv,rfl⟩ := (mem_imageM d).mp hA
  obtain ⟨n,hn,rfl⟩ := (CHStage.range_iff hf).mp hv
  exact h n hn

#print axioms mem_limitSet
#print axioms count_limitSet
#print axioms level_limitSet
end E949.Prep.Code
