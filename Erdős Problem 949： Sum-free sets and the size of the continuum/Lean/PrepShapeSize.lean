import PrepShapeMem
import PrepMasterDecode
import PrepMorassCompat
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.CHStage
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem poset_bound {K : M} (hk : IsInfCardinalM K)
    (large : CardLeM (succCardM (omegaM M)) K)
    (exp : CardLeM (funsM (omegaM M) K) K) : CardLeM (poset K).P K := by
  let N := smallSub (omegaM M) K ×ₘ succCardM (omegaM M)
  let E := (K ×ₘ K) ×ₘ succCardM (omegaM M)
  have sm : ∀ A, CardLeM A K → CardLeM (smallSub (omegaM M) A) K :=
    fun A h => smallSub_bound hk (cardLeM_trans (funs_mono h) exp)
  have sn := cardLeM_prod hk (smallSub_bound hk exp) large
  have se := cardLeM_prod hk (cardLeM_prod hk (cardLeM_refl _) (cardLeM_refl _)) large
  have one := cardLeM_trans (CH.countable_singleton (emptyM M)) (cardLeM_of_subM hk.2)
  apply cardLeM_trans _ (cardLeM_union hk one (cardLeM_prod hk (sm N sn)
    (cardLeM_prod hk sn (cardLeM_prod hk (smallSub_bound hk exp)
      (cardLeM_prod hk (sm N sn) (sm E se))))))
  apply cardLeM_of_subM
  intro p hp
  apply mem_unionM.mpr
  rcases mem_poset.mp hp with rfl|h
  · exact Or.inl (mem_pairM.mpr (Or.inl rfl))
  have ns : nodeCode p ⊆ₘ N := by
    intro a ha
    have bound := cardLeM_trans (cardLeM_of_subM (h.2.1.2.1 _ ha)) h.2.1.2.2.2.2.2.1
    obtain ⟨X,r,sub,rfl⟩ := h.node_mem ha
    rw [fstM_opairM] at bound
    exact opairM_mem_prodM.mpr ⟨mem_smallSub.mpr ⟨sub,bound⟩,r.property⟩
  have ss := h.2.1.2.2.2.1
  right
  rw [h.normal]
  simp only [pack,opairM_mem_prodM]
  exact ⟨mem_smallSub.mpr ⟨ns,h.2.1.2.2.2.2.1⟩,ns _ h.2.1.1,
    mem_smallSub.mpr ⟨h.parts.2.2.2.1,cardLeM_trans (cardLeM_of_subM h.2.1.2.2.1)
      h.2.1.2.2.2.2.2.1⟩,
    mem_smallSub.mpr ⟨fun a ha => ns _ (ss _ ha),
      cardLeM_trans (cardLeM_of_subM ss) h.2.1.2.2.2.2.1⟩,
    mem_smallSub.mpr ⟨h.parts.2.2.2.2.2,h.edge_count⟩⟩
#print axioms poset_bound
end E949.Prep.Code
