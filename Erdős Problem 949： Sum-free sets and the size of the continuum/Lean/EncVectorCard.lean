import EncVectorInternal
import EncRat
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] {K Q z r κ : M}

theorem single_vector (hr : r ∈ₘ Q) (hn : r ≠ z) {i : M} (hi : i ∈ₘ K) :
    singM (opairM i r) ∈ₘ vectors K Q z := by
  apply mem_vectors.mpr
  refine ⟨?_,?_,?_⟩
  · have eq : singM (opairM i r) = insertM (opairM i r) (emptyM M) := by
      apply extM
      intro p
      rw [mem_singM,mem_insertM]
      exact ⟨Or.inl,fun h => h.resolve_right (notMem_emptyM p)⟩
    rw [eq]
    exact isFiniteM_insert isFiniteM_empty
  · intro p h
    rw [mem_singM.mp h]
    exact opairM_mem_prodM.mpr ⟨hi,hr⟩
  · intro a b h
    have he := (opairM_inj (mem_singM.mp h)).2
    exact ⟨he ▸ hn, fun _ hc => he.trans (opairM_inj (mem_singM.mp hc)).2.symm⟩

theorem vectors_lower (K : M) (hr : r ∈ₘ Q) (hn : r ≠ z) :
    CardLeM K (vectors K Q z) := by
  have hdef : DefFn1 M (fun i => singM (opairM i r)) :=
    (DefFn2.fix_right defFn2_opairM r).comp defFn1_singM
  have hmap : ∀ i, i ∈ₘ K → singM (opairM i r) ∈ₘ vectors K Q z :=
    fun _ hi => single_vector hr hn hi
  refine ⟨mkFuncM K hdef,isFuncM_mkFuncM hdef hmap,?_⟩
  intro a ha b hb h
  rw [appM_mkFuncM hdef hmap ha,appM_mkFuncM hdef hmap hb] at h
  exact (opairM_inj (singM_inj h)).1

theorem vectors_bound (z : M) (hκ : IsInfCardinalM κ) (hk : CardLeM K κ)
    (hq : CardLeM Q κ) : CardLeM (vectors K Q z) κ :=
  cardLeM_trans (cardLeM_of_subM (sepM_sub (defVectorM K Q z)))
    (cardLeM_finSubM hκ (cardLeM_prod hκ hk hq))

theorem vectors_countable (F : CompleteOrderedFieldM M) (hc : CardLeM K (omegaM M)) :
    CardLeM (vectors K (ratSetM F) (rat F 0)) (omegaM M) :=
  vectors_bound _ ⟨omegaM_isCardinal,subM_refl _⟩ hc (cardLeM_ratSetM F)

theorem vectors_card (F : CompleteOrderedFieldM M) (hκ : IsInfCardinalM κ) :
    CardEqM (vectors κ (ratSetM F) (rat F 0)) κ := by
  apply cardLeM_antisymm
  · exact vectors_bound _ hκ (cardLeM_of_subM (subM_refl _))
      (cardLeM_trans (cardLeM_ratSetM F) (cardLeM_of_subM hκ.2))
  · exact vectors_lower κ (rat_mem F 1) (fun e => one_ne_zero (rat_inj F e))
#print axioms vectors_countable
#print axioms vectors_card
end E949.Enc
